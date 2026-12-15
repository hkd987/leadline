import type { Result } from './result.ts';
import { err, ok } from './result.ts';

/** A `@proves` symbol reference: `name`, `module.name`, or `Class.method(long,int)`. */
export interface SymbolRef {
  readonly path: readonly string[];
  /** Parameter types, when the reference carries a signature (Java overloads). */
  readonly signature?: readonly string[];
}

export function parseSymbolRef(text: string): Result<SymbolRef, string> {
  const match = /^([^()]+?)(?:\(([^()]*)\))?$/u.exec(text);
  const head = match?.[1];
  if (head === undefined) {
    return err(`"${text}" is not a symbol reference; expected name, module.name or Class.method(type, ...).`);
  }
  const path = head.split('.');
  if (path.some((p) => !/^[\p{L}_$][\p{L}\p{N}_$]*$/u.test(p))) {
    return err(`"${text}" is not a symbol reference; each dotted part must be an identifier.`);
  }
  const params = match?.[2];
  if (params === undefined) {
    return ok({ path });
  }
  const signature = params.length === 0 ? [] : params.split(',').map((p) => p.replace(/\s+/gu, ''));
  return ok({ path, signature });
}

/** A function or method found in the domain sources by a language adapter. */
export interface Declaration {
  /** Stable id, such as `src/domain/fee.ts#calculateFee`. */
  readonly id: string;
  /** Qualifying path, outermost first: module path segments, enclosing classes, then the name. */
  readonly qualifiedPath: readonly string[];
  readonly parameterTypes: readonly string[];
}

function endsWith(full: readonly string[], suffix: readonly string[]): boolean {
  if (suffix.length > full.length) {
    return false;
  }
  const offset = full.length - suffix.length;
  return suffix.every((part, i) => full[offset + i] === part);
}

function sameSignature(a: readonly string[], b: readonly string[]): boolean {
  return a.length === b.length && a.every((t, i) => t === b[i]);
}

export type MatchFailure = { readonly kind: 'none' } | { readonly kind: 'ambiguous'; readonly candidates: readonly string[] };

/** Resolves a reference to exactly one declaration, or says why it cannot. */
export function matchSymbol<D extends Declaration>(ref: SymbolRef, declarations: readonly D[]): Result<D, MatchFailure> {
  const matches = declarations.filter(
    (d) => endsWith(d.qualifiedPath, ref.path) && (ref.signature === undefined || sameSignature(ref.signature, d.parameterTypes)),
  );
  const [only] = matches;
  if (only === undefined) {
    return err({ kind: 'none' });
  }
  if (matches.length > 1) {
    return err({ kind: 'ambiguous', candidates: matches.map((m) => m.id).sort() });
  }
  return ok(only);
}

/**
 * Every declaration reachable from `roots` through `calls`, roots included, sorted.
 * The source hash of a rule covers this set, so a change to a callee makes the proof stale.
 */
export function callClosure(roots: readonly string[], calls: ReadonlyMap<string, readonly string[]>): readonly string[] {
  const seen = new Set<string>();
  const pending = [...roots];
  for (let next = pending.pop(); next !== undefined; next = pending.pop()) {
    if (!seen.has(next)) {
      seen.add(next);
      pending.push(...(calls.get(next) ?? []));
    }
  }
  return [...seen].sort();
}
