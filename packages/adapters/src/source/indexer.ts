import { existsSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import type { Language, Result } from '@leadline/core';
import { err, ok } from '@leadline/core';
import type { Hasher, SourceDeclaration, SourceFile, SourceIndexer } from '@leadline/ports';
import { Language as TsLanguage, Parser } from 'web-tree-sitter';
import type { Node } from 'web-tree-sitter';
import type { LanguageSpec } from './specs.ts';
import { SPECS } from './specs.ts';

/** Nodes whose bodies hold no further indexable declarations. */
const OPAQUE = new Set([
  'arrow_function', 'function_expression', 'generator_function', 'function_declaration', 'generator_function_declaration',
  'method_definition', 'method_declaration', 'constructor_declaration', 'lambda_expression', 'function_definition', 'lambda',
]);

/**
 * The folder holding the grammar `.wasm` files: `grammars/` beside the bundle, or the package's own
 * `grammars/` folder when running from source.
 */
export function findGrammarsDir(candidates: readonly URL[]): string | undefined {
  return candidates.map((u) => fileURLToPath(u)).find((dir) => existsSync(`${dir}/tree-sitter-typescript.wasm`));
}

/** A bundled install keeps web-tree-sitter's own wasm beside the grammars; from source, the package finds it. */
export function runtimeOptions(grammarsDir: string): { locateFile: () => string } | undefined {
  const runtime = `${grammarsDir}/web-tree-sitter.wasm`;
  return existsSync(runtime) ? { locateFile: () => runtime } : undefined;
}

const DEFAULT_GRAMMARS = [new URL('./grammars/', import.meta.url), new URL('../../grammars/', import.meta.url)];

function named(node: Node): readonly Node[] {
  return node.namedChildren;
}

/** Serializes a syntax tree with structure but without whitespace or comments, so neither changes the hash. */
function serialize(node: Node, comments: ReadonlySet<string>): string {
  if (comments.has(node.type)) {
    return '';
  }
  if (node.childCount === 0) {
    return node.text;
  }
  const parts = node.children.map((c) => serialize(c, comments)).filter((p) => p.length > 0);
  return `(${node.type} ${parts.join(' ')})`;
}

function firstErrorLine(node: Node): number | undefined {
  if (node.type === 'ERROR' || node.isMissing) {
    return node.startPosition.row + 1;
  }
  for (const child of node.children) {
    const line = child.hasError ? firstErrorLine(child) : undefined;
    if (line !== undefined) {
      return line;
    }
  }
  return undefined;
}

function collect(node: Node, spec: LanguageSpec, calls: Set<string>, reads: Set<string>): void {
  const callee = spec.callee(node);
  if (callee !== undefined) {
    calls.add(callee);
  }
  const read = spec.nondeterminism(node);
  if (read !== undefined) {
    reads.add(read);
  }
  for (const child of named(node)) {
    collect(child, spec, calls, reads);
  }
}

function indexTree(spec: LanguageSpec, path: string, root: Node, hasher: Hasher): SourceFile {
  const modulePath = spec.modulePath(path, root);
  const declarations: SourceDeclaration[] = [];
  const ids = new Set<string>();
  const visit = (node: Node, containers: readonly string[]): void => {
    for (const child of named(node)) {
      const found = spec.declaration(child);
      if (found !== undefined) {
        const calls = new Set<string>();
        const reads = new Set<string>();
        collect(found.fn, spec, calls, reads);
        const parameterTypes = spec.parameterTypes(found.fn);
        const local = [...containers, found.name].join('.');
        const base = `${path}#${local}${spec.language === 'java' ? `(${parameterTypes.join(',')})` : ''}`;
        const line = found.hashed.startPosition.row + 1;
        const id = ids.has(base) ? `${base}@${line}` : base;
        ids.add(id);
        declarations.push({
          id,
          language: spec.language,
          file: path,
          line,
          qualifiedPath: [...modulePath, ...containers, found.name],
          parameterTypes,
          exported: spec.exported(found.hashed, found.name),
          isAsync: spec.isAsync(found.fn),
          ownHash: hasher.sha256(`${spec.language}\n${serialize(found.hashed, spec.comments)}`),
          calls: [...calls].sort(),
          nondeterminism: [...reads].sort(),
        });
      } else if (spec.containers.has(child.type)) {
        const name = child.childForFieldName('name')?.text;
        visit(child, name === undefined ? containers : [...containers, name]);
      } else if (!OPAQUE.has(child.type)) {
        visit(child, containers);
      }
    }
  };
  visit(root, []);
  return { language: spec.language, path, declarations, imports: spec.imports(root) };
}

/** Indexes domain source files with tree-sitter grammars loaded from WebAssembly. */
export async function createSourceIndexer(
  hasher: Hasher,
  grammarCandidates: readonly URL[] = DEFAULT_GRAMMARS,
): Promise<Result<SourceIndexer, string>> {
  const grammarsDir = findGrammarsDir(grammarCandidates);
  if (grammarsDir === undefined) {
    return err('Leadline cannot find its tree-sitter grammars; the installation is incomplete.');
  }
  await Parser.init(runtimeOptions(grammarsDir));
  const parsers = new Map<Language, Promise<Parser>>();
  const parserFor = (language: Language): Promise<Parser> => {
    let parser = parsers.get(language);
    if (parser === undefined) {
      parser = TsLanguage.load(`${grammarsDir}/tree-sitter-${language}.wasm`).then((grammar) => new Parser().setLanguage(grammar));
      parsers.set(language, parser);
    }
    return parser;
  };
  return ok({
    async index(language: Language, path: string, text: string): Promise<Result<SourceFile, string>> {
      let parser: Parser;
      try {
        parser = await parserFor(language);
      } catch (e) {
        parsers.delete(language);
        return err(`Leadline cannot load its ${language} grammar: ${String(e)}`);
      }
      const tree = parser.parse(text);
      // parse() returns null only without a language or when cancelled; neither happens here.
      /* v8 ignore next 3 -- @preserve */
      if (tree === null) {
        return err(`${path}: the ${language} parser produced no tree`);
      }
      try {
        const errorLine = firstErrorLine(tree.rootNode);
        if (errorLine !== undefined) {
          return err(`${path}:${errorLine}: syntax error; Leadline cannot read declarations from this file`);
        }
        return ok(indexTree(SPECS[language], path, tree.rootNode, hasher));
      } finally {
        tree.delete();
      }
    },
  });
}
