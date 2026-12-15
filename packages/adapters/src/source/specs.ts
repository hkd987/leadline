import type { Language } from '@leadline/core';
import type { Node } from 'web-tree-sitter';

/** What differs between languages when indexing domain sources. */
export interface LanguageSpec {
  readonly language: Language;
  readonly comments: ReadonlySet<string>;
  /** Nodes whose name joins the qualified path of the declarations inside them, such as classes. */
  readonly containers: ReadonlySet<string>;
  /** The declaration a node introduces, if any. `hashed` is the node whose text the hash covers. */
  declaration(node: Node): { readonly name: string; readonly fn: Node; readonly hashed: Node } | undefined;
  modulePath(file: string, root: Node): readonly string[];
  parameterTypes(fn: Node): readonly string[];
  isAsync(fn: Node): boolean;
  exported(declaration: Node, name: string): boolean;
  /** The callee name if the node is a call. */
  callee(node: Node): string | undefined;
  /** A clock or randomness read, if the node is one, such as `Date.now`. */
  nondeterminism(node: Node): string | undefined;
  imports(root: Node): readonly string[];
}

const compact = (text: string): string => text.replace(/\s+/gu, '');

function children(node: Node): readonly Node[] {
  return node.namedChildren;
}

/** Text of a field, or '' when the node has none. */
function fieldText(node: Node, field: string): string {
  return node.childForFieldName(field)?.text ?? '';
}

/** Named children of a field, or none when the node has no such field. */
export function fieldChildren(node: Node, field: string): readonly Node[] {
  const child = node.childForFieldName(field);
  return child === null ? [] : children(child);
}

function hasKeyword(node: Node, keyword: string): boolean {
  return node.children.some((c) => c.type === keyword);
}

function pathSegments(file: string, extension: string): readonly string[] {
  return file.slice(0, file.length - extension.length).split('/');
}

const TS_FUNCTIONS = new Set(['function_declaration', 'generator_function_declaration', 'method_definition']);
const TS_FUNCTION_VALUES = new Set(['arrow_function', 'function_expression', 'generator_function']);
const TS_NONDETERMINISM = new Set(['Date.now', 'Math.random', 'performance.now', 'crypto.randomUUID', 'crypto.getRandomValues']);

export const typescriptSpec: LanguageSpec = {
  language: 'typescript',
  comments: new Set(['comment']),
  containers: new Set(['class_declaration', 'abstract_class_declaration', 'class']),
  declaration(node) {
    const name = node.childForFieldName('name')?.text;
    if (name === undefined) {
      return undefined;
    }
    if (TS_FUNCTIONS.has(node.type)) {
      return { name, fn: node, hashed: node };
    }
    const value = node.childForFieldName('value');
    if (node.type === 'variable_declarator' && value !== null && TS_FUNCTION_VALUES.has(value.type)) {
      return { name, fn: value, hashed: node };
    }
    return undefined;
  },
  modulePath: (file) => pathSegments(file, file.endsWith('.tsx') ? '.tsx' : '.ts'),
  parameterTypes(fn) {
    // `x => x` has a single untyped `parameter` instead of a `parameters` list.
    return fn.childForFieldName('parameter') === null
      ? fieldChildren(fn, 'parameters').map((p) => compact(fieldText(p, 'type').replace(/^\??:/u, '')))
      : [''];
  },
  isAsync: (fn) => hasKeyword(fn, 'async'),
  exported(declaration) {
    for (let n = declaration.parent; n !== null && n.type !== 'program'; n = n.parent) {
      if (n.type === 'export_statement') {
        return true;
      }
    }
    return false;
  },
  callee(node) {
    if (node.type !== 'call_expression') {
      return undefined;
    }
    const fn = node.childForFieldName('function');
    if (fn?.type === 'identifier') {
      return fn.text;
    }
    return fn?.type === 'member_expression' ? fn.childForFieldName('property')?.text : undefined;
  },
  nondeterminism(node) {
    if (node.type === 'call_expression') {
      const text = compact(fieldText(node, 'function'));
      return TS_NONDETERMINISM.has(text) ? text : undefined;
    }
    if (node.type === 'new_expression' && fieldText(node, 'constructor') === 'Date') {
      return 'new Date';
    }
    return undefined;
  },
  imports: (root) =>
    children(root)
      .filter((n) => n.type === 'import_statement')
      .map((n) => fieldText(n, 'source').slice(1, -1)),
};

const JAVA_NONDETERMINISM = new Set([
  'System.currentTimeMillis', 'System.nanoTime', 'Math.random', 'Instant.now', 'LocalDate.now', 'LocalDateTime.now',
  'ZonedDateTime.now', 'Clock.systemUTC', 'UUID.randomUUID',
]);

export const javaSpec: LanguageSpec = {
  language: 'java',
  comments: new Set(['line_comment', 'block_comment']),
  containers: new Set(['class_declaration', 'interface_declaration', 'record_declaration', 'enum_declaration']),
  declaration(node) {
    const name = node.childForFieldName('name')?.text;
    return node.type === 'method_declaration' && name !== undefined ? { name, fn: node, hashed: node } : undefined;
  },
  modulePath(_file, root) {
    const pkg = children(root).find((n) => n.type === 'package_declaration');
    return pkg === undefined ? [] : compact(pkg.text).replace(/^package/u, '').replace(/;$/u, '').split('.');
  },
  parameterTypes(fn) {
    return fieldChildren(fn, 'parameters').map((p) =>
      // A spread parameter has no type field: `int... xs` becomes `int...`.
      p.type === 'spread_parameter' ? compact(p.text.replace(/^(?:final\s+)?/u, '').replace(/\s*[\p{L}_$][\p{L}\p{N}_$]*$/u, '')) : compact(fieldText(p, 'type')),
    );
  },
  isAsync: () => false,
  exported: (declaration) => children(declaration).some((c) => c.type === 'modifiers' && /\bpublic\b/u.test(c.text)),
  callee: (node) => (node.type === 'method_invocation' ? node.childForFieldName('name')?.text : undefined),
  nondeterminism(node) {
    if (node.type === 'method_invocation') {
      const text = `${fieldText(node, 'object')}.${fieldText(node, 'name')}`;
      return JAVA_NONDETERMINISM.has(text) ? text : undefined;
    }
    const type = fieldText(node, 'type');
    return node.type === 'object_creation_expression' && (type === 'Random' || type === 'SecureRandom') ? `new ${type}` : undefined;
  },
  imports: (root) =>
    children(root)
      .filter((n) => n.type === 'import_declaration')
      .map((n) => compact(n.text.replace(/^import\s+(static\s+)?/u, '').replace(/;$/u, ''))),
};

const PY_NONDETERMINISM = new Set([
  'time.time', 'time.time_ns', 'time.monotonic', 'time.perf_counter', 'datetime.now', 'datetime.utcnow', 'datetime.datetime.now',
  'datetime.datetime.utcnow', 'date.today', 'datetime.date.today', 'uuid.uuid4', 'uuid.uuid1', 'os.urandom',
  // String hashes change per process (PYTHONHASHSEED) and ids are memory addresses.
  'hash', 'id',
]);

export const pythonSpec: LanguageSpec = {
  language: 'python',
  comments: new Set(['comment']),
  containers: new Set(['class_definition']),
  declaration(node) {
    const name = node.childForFieldName('name')?.text;
    if (node.type !== 'function_definition' || name === undefined) {
      return undefined;
    }
    const parent = node.parent;
    return { name, fn: node, hashed: parent?.type === 'decorated_definition' ? parent : node };
  },
  modulePath(file) {
    const segments = pathSegments(file, '.py');
    return segments[segments.length - 1] === '__init__' ? segments.slice(0, -1) : segments;
  },
  parameterTypes: (fn) => fieldChildren(fn, 'parameters').map((p) => compact(fieldText(p, 'type'))),
  isAsync: (fn) => hasKeyword(fn, 'async'),
  exported: (_declaration, name) => !name.startsWith('_'),
  callee(node) {
    if (node.type !== 'call') {
      return undefined;
    }
    const fn = node.childForFieldName('function');
    if (fn?.type === 'identifier') {
      return fn.text;
    }
    return fn?.type === 'attribute' ? fn.childForFieldName('attribute')?.text : undefined;
  },
  nondeterminism(node) {
    if (node.type !== 'call') {
      return undefined;
    }
    const text = compact(fieldText(node, 'function'));
    return PY_NONDETERMINISM.has(text) || text.startsWith('random.') ? text : undefined;
  },
  imports: (root) =>
    children(root).flatMap((n) => {
      if (n.type === 'import_statement') {
        return children(n).map((c) => (c.type === 'aliased_import' ? fieldText(c, 'name') : c.text));
      }
      return n.type === 'import_from_statement' ? [fieldText(n, 'module_name')] : [];
    }),
};

export const SPECS: Readonly<Record<Language, LanguageSpec>> = { typescript: typescriptSpec, java: javaSpec, python: pythonSpec };
