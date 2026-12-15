import { copyFileSync, mkdtempSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { describe, expect, it } from 'vitest';
import type { SourceFile, SourceIndexer } from '@leadline/ports';
import type { Language } from '@leadline/core';
import { nodeHasher } from '../system.ts';
import { createSourceIndexer, findGrammarsDir, runtimeOptions } from './indexer.ts';
import { fieldChildren } from './specs.ts';
import { Language as Grammar, Parser } from 'web-tree-sitter';

const created = await createSourceIndexer(nodeHasher);
if (!created.ok) {
  throw new Error(created.error);
}
const indexer: SourceIndexer = created.value;

async function index(language: Language, path: string, text: string): Promise<SourceFile> {
  const result = await indexer.index(language, path, text);
  if (!result.ok) {
    throw new Error(result.error);
  }
  return result.value;
}

const byName = (file: SourceFile, name: string) => {
  const found = file.declarations.find((d) => d.qualifiedPath.at(-1) === name);
  if (found === undefined) {
    throw new Error(`no declaration ${name}`);
  }
  return found;
};

describe('typescript', () => {
  const source = `import { helper } from './helper.ts';
import fs from 'node:fs';
// Computes the fee.
export function calculateFee(balance: number, tiers: Array<Tier>): number {
  return Math.min(cap(balance), helper.round(balance)) + Date.now() * 0;
}
const cap = (n: number) => n;
export const asyncThing = async function (q: number) { return new Date(); };
export class Fees { total(xs: number[]) { return xs.length + Math.random() + g()(); } }
export const Anon = class { inside(n?: number) { return n; } };
const id = x => x;
export default function () { function hidden() {} }
function* gen() {}
`;

  it('finds functions, arrow and function-expression constants, and methods', async () => {
    const file = await index('typescript', 'src/domain/fee.ts', source);
    expect(file.declarations.map((d) => [d.id, d.line, d.exported, d.isAsync])).toEqual([
      ['src/domain/fee.ts#calculateFee', 4, true, false],
      ['src/domain/fee.ts#cap', 7, false, false],
      ['src/domain/fee.ts#asyncThing', 8, true, true],
      ['src/domain/fee.ts#Fees.total', 9, true, false],
      ['src/domain/fee.ts#inside', 10, true, false],
      ['src/domain/fee.ts#id', 11, false, false],
      ['src/domain/fee.ts#gen', 13, false, false],
    ]);
    expect(file.imports).toEqual(['./helper.ts', 'node:fs']);
  });

  it('reads qualified paths, parameter types, calls and clock reads', async () => {
    const file = await index('typescript', 'src/domain/fee.ts', source);
    expect(byName(file, 'calculateFee')).toMatchObject({
      qualifiedPath: ['src', 'domain', 'fee', 'calculateFee'],
      parameterTypes: ['number', 'Array<Tier>'],
      calls: ['cap', 'min', 'now', 'round'],
      nondeterminism: ['Date.now'],
    });
    expect(byName(file, 'asyncThing').nondeterminism).toEqual(['new Date']);
    expect(byName(file, 'total')).toMatchObject({
      qualifiedPath: ['src', 'domain', 'fee', 'Fees', 'total'],
      calls: ['g', 'random'],
      nondeterminism: ['Math.random'],
    });
    expect(byName(file, 'inside').parameterTypes).toEqual(['number']);
    expect(byName(file, 'id').parameterTypes).toEqual(['']);
  });

  it('hashes the syntax tree, ignoring whitespace and comments', async () => {
    const a = byName(await index('typescript', 'a.ts', 'export function f(a: number) { return a + 1; }'), 'f');
    const b = byName(await index('typescript', 'a.ts', 'export function f(a:number){\n  // one more\n  return a+1 /* sum */;\n}'), 'f');
    const c = byName(await index('typescript', 'a.ts', 'export function f(a: number) { return a + 2; }'), 'f');
    expect(a.ownHash).toBe(b.ownHash);
    expect(a.ownHash).not.toBe(c.ownHash);
    expect(a.ownHash).toMatch(/^sha256:[0-9a-f]{64}$/u);
  });

  it('reads .tsx module paths and untyped parameters', async () => {
    const file = await index('typescript', 'src/view.tsx', 'export function v(a, b?: string) { return a; }');
    expect(byName(file, 'v')).toMatchObject({ qualifiedPath: ['src', 'view', 'v'], parameterTypes: ['', 'string'] });
  });

  it('disambiguates duplicate names by line', async () => {
    const file = await index('typescript', 'd.ts', 'function f() {}\nfunction f() {}\n');
    expect(file.declarations.map((d) => d.id)).toEqual(['d.ts#f', 'd.ts#f@2']);
  });

  it('reports syntax errors with a line', async () => {
    expect(await indexer.index('typescript', 'bad.ts', 'const ok = 1;\nfunction (\n')).toEqual({
      ok: false,
      error: 'bad.ts:2: syntax error; Leadline cannot read declarations from this file',
    });
  });

  it('reports a missing token as a syntax error', async () => {
    const result = await indexer.index('typescript', 'm.ts', 'function f() { return (1 + 2; }');
    expect(result.ok).toBe(false);
  });
});

describe('java', () => {
  const source = `package com.acme.domain;
import java.io.File;
import static java.lang.Math.max;
/** Fees. */
public class Fee {
  public static long calculate(long balance, List<Integer> tiers) { return max(0, helper(balance)) + System.currentTimeMillis(); }
  static long calculate(int balance) { return new Random().nextInt() + new SecureRandom().nextInt() + new Other().x(); }
  private long helper(long b) { // comment
    return b;
  }
  long sum(final int... xs) { return 0; }
  class Inner { int m() { return 1; } }
}
interface Rates { default int rate(int[] a) { return 0; } }
record Money(long cents) { long twice() { return cents * 2; } }
enum Tier { LOW; int floor() { return 1; } }
`;

  it('finds methods in classes, interfaces, records and enums with signatures in ids', async () => {
    const file = await index('java', 'src/main/java/com/acme/domain/Fee.java', source);
    expect(file.declarations.map((d) => d.id.split('#')[1])).toEqual([
      'Fee.calculate(long,List<Integer>)',
      'Fee.calculate(int)',
      'Fee.helper(long)',
      'Fee.sum(int...)',
      'Fee.Inner.m()',
      'Rates.rate(int[])',
      'Money.twice()',
      'Tier.floor()',
    ]);
    expect(file.imports).toEqual(['java.io.File', 'java.lang.Math.max']);
  });

  it('reads package-qualified paths, visibility, calls and clock reads', async () => {
    const file = await index('java', 'src/main/java/com/acme/domain/Fee.java', source);
    const [first, second] = file.declarations;
    expect(first).toMatchObject({
      qualifiedPath: ['com', 'acme', 'domain', 'Fee', 'calculate'],
      parameterTypes: ['long', 'List<Integer>'],
      exported: true,
      isAsync: false,
      calls: ['currentTimeMillis', 'helper', 'max'],
      nondeterminism: ['System.currentTimeMillis'],
    });
    expect(second).toMatchObject({ exported: false, nondeterminism: ['new Random', 'new SecureRandom'] });
  });

  it('works without a package and ignores comments in hashes', async () => {
    const a = await index('java', 'F.java', 'class F { int f() { return 1; } }');
    const b = await index('java', 'F.java', 'class F {\n  // c\n  int f() { /* c */ return 1; }\n}');
    expect(a.declarations[0]?.qualifiedPath).toEqual(['F', 'f']);
    expect(a.declarations[0]?.ownHash).toBe(b.declarations[0]?.ownHash);
  });
});

describe('python', () => {
  const source = `import os, numpy as np
from .adapters import db
from datetime import datetime
async def calculate_fee(balance: int, tiers) -> int:
    """Return the fee."""
    return helper(balance) + obj.round(tiers) + time.time()

class Fees:
    @staticmethod
    def total(xs: list[int], *, cap: int = 3):
        # a comment
        return random.randint(0, 1) + handlers['k']()

    def _private(self):
        def nested():
            pass
        return datetime.now() + hash(self)
`;

  it('finds functions and methods, with decorators in the hash', async () => {
    const file = await index('python', 'src/app/domain/fee.py', source);
    expect(file.declarations.map((d) => [d.id, d.line, d.exported, d.isAsync])).toEqual([
      ['src/app/domain/fee.py#calculate_fee', 4, true, true],
      ['src/app/domain/fee.py#Fees.total', 9, true, false],
      ['src/app/domain/fee.py#Fees._private', 14, false, false],
    ]);
    expect(file.imports).toEqual(['os', 'numpy', '.adapters', 'datetime']);
  });

  it('reads module paths, parameter types, calls and clock reads', async () => {
    const file = await index('python', 'src/app/domain/fee.py', source);
    expect(byName(file, 'calculate_fee')).toMatchObject({
      qualifiedPath: ['src', 'app', 'domain', 'fee', 'calculate_fee'],
      parameterTypes: ['int', ''],
      calls: ['helper', 'round', 'time'],
      nondeterminism: ['time.time'],
    });
    expect(byName(file, 'total')).toMatchObject({ parameterTypes: ['list[int]', '', 'int'], nondeterminism: ['random.randint'] });
    expect(byName(file, '_private').nondeterminism).toEqual(['datetime.now', 'hash']);
  });

  it('treats __init__.py as its package and changes the hash with a decorator', async () => {
    const plain = await index('python', 'pkg/domain/__init__.py', 'def f():\n    return 1\n');
    const decorated = await index('python', 'pkg/domain/__init__.py', '@cache\ndef f():\n    return 1\n');
    expect(plain.declarations[0]?.qualifiedPath).toEqual(['pkg', 'domain', 'f']);
    expect(plain.declarations[0]?.ownHash).not.toBe(decorated.declarations[0]?.ownHash);
  });

  it('keeps block structure in the hash', async () => {
    const a = await index('python', 'm.py', 'def f(a):\n    if a:\n        g()\n    h()\n');
    const b = await index('python', 'm.py', 'def f(a):\n    if a:\n        g()\n        h()\n');
    expect(a.declarations[0]?.ownHash).not.toBe(b.declarations[0]?.ownHash);
  });
});

describe('grammar location', () => {
  it('finds the first folder with the grammars', () => {
    expect(findGrammarsDir([new URL('file:///nonexistent/'), new URL('../../grammars/', import.meta.url)])).toMatch(/grammars\/?$/u);
    expect(findGrammarsDir([new URL('file:///nonexistent/')])).toBeUndefined();
  });

  it('reports a missing installation', async () => {
    expect(await createSourceIndexer(nodeHasher, [new URL('file:///nonexistent/')])).toEqual({
      ok: false,
      error: 'Leadline cannot find its tree-sitter grammars; the installation is incomplete.',
    });
  });

  it('reports a grammar that cannot be loaded', async () => {
    const dir = mkdtempSync(join(tmpdir(), 'leadline-grammars-'));
    copyFileSync(new URL('../../grammars/tree-sitter-typescript.wasm', import.meta.url), join(dir, 'tree-sitter-typescript.wasm'));
    // A bundled install keeps the runtime wasm beside the grammars.
    copyFileSync(new URL('web-tree-sitter.wasm', import.meta.resolve('web-tree-sitter')), join(dir, 'web-tree-sitter.wasm'));
    const partial = await createSourceIndexer(nodeHasher, [pathToFileURL(`${dir}/`)]);
    expect(partial.ok).toBe(true);
    if (partial.ok) {
      const result = await partial.value.index('java', 'A.java', 'class A {}');
      expect(!result.ok && result.error).toMatch(/^Leadline cannot load its java grammar: /u);
    }
    expect(runtimeOptions(dir)?.locateFile()).toBe(join(dir, 'web-tree-sitter.wasm'));
    expect(runtimeOptions('/nonexistent')).toBeUndefined();
  });
});

describe('fieldChildren', () => {
  it('returns no children for a missing field', async () => {
    const parser = new Parser().setLanguage(await Grammar.load(new URL('../../grammars/tree-sitter-python.wasm', import.meta.url).pathname));
    const tree = parser.parse('x = 1\n');
    expect(tree === null ? 'no tree' : fieldChildren(tree.rootNode, 'parameters')).toEqual([]);
  });
});
