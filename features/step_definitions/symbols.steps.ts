// Steps for features/core/symbols.feature: parsing, matching and the call closure.
import assert from 'node:assert/strict';
import { Before, Given, Then, When } from '@cucumber/cucumber';
import type { Declaration, SymbolRef } from '../../packages/core/src/index.ts';
import { callClosure, matchSymbol, parseSymbolRef } from '../../packages/core/src/index.ts';

let ref: SymbolRef | undefined;
let declarations: Declaration[] = [];
let calls = new Map<string, string[]>();

Before(() => {
  ref = undefined;
  declarations = [];
  calls = new Map();
});

const list = (text: string): string[] => text.split(',').map((s) => s.trim());

function parse(text: string): SymbolRef {
  const parsed = parseSymbolRef(text);
  assert.ok(parsed.ok, `${text} does not parse`);
  return parsed.value;
}

When('the symbol reference {string} is parsed', (text: string) => {
  ref = parse(text);
});
Then('its parts are {string} and its signature is {string}', (parts: string, signature: string) => {
  assert.deepEqual(ref, { path: list(parts), signature: list(signature) });
});

Given('the declarations {string} and {string}', (a: string, b: string) => {
  declarations = [a, b].map((id) => {
    const parsed = parse(id);
    return { id, qualifiedPath: parsed.path, parameterTypes: parsed.signature ?? [] };
  });
});
Then('the reference {string} is ambiguous', (text: string) => {
  const match = matchSymbol(parse(text), declarations);
  assert.deepEqual(match, { ok: false, error: { kind: 'ambiguous', candidates: declarations.map((d) => d.id).sort() } });
});
Then('the reference {string} resolves to {string}', (text: string, id: string) => {
  const match = matchSymbol(parse(text), declarations);
  assert.ok(match.ok);
  assert.equal(match.value.id, id);
});
Then('the reference {string} matches nothing', (text: string) => {
  assert.deepEqual(matchSymbol(parse(text), declarations), { ok: false, error: { kind: 'none' } });
});

Given('the calls {string}', (text: string) => {
  for (const [from = '', to = ''] of list(text).map((c) => c.split('->').map((s) => s.trim()))) {
    calls.set(from, [...(calls.get(from) ?? []), to]);
  }
});
Then('the call closure of {string} is {string}', (roots: string, expected: string) => {
  assert.deepEqual(callClosure(list(roots), calls), list(expected));
});
