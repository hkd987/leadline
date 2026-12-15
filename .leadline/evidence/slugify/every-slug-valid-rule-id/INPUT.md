# Input

## Functions under test

`export function slugify(text: string): string` and
`export function isRuleId(id: string): boolean` in `packages/core/src/text.ts` of the Leadline
repository, revision `482abda` (file SHA-256
`7b71f4526888eefea24df2a4334067d010a1fac80985a23f3eec41f551319e23`), copied unchanged as
`text.ts`. `slugify` calls `String.prototype.normalize`, `replace`, `toLowerCase`, `split`,
`Array.prototype.filter` and `Set.prototype.has`; `isRuleId` calls `RegExp.prototype.test`.

```ts
const STOP_WORDS: ReadonlySet<string> = new Set(['a', 'an', 'and', 'are', 'be', 'is', 'it', 'its', 'of', 'or', 'the', 'to']);
const MAX_SLUG_LENGTH = 64;

/**
 * The rule id derived from rule text: lowercase ASCII words joined by `-`, with
 * filler words dropped. "Fee is never negative and never exceeds the cap"
 * becomes `fee-never-negative-never-exceeds-cap`.
 */
export function slugify(text: string): string {
  const words = text
    .normalize('NFKD')
    .replace(/\p{M}/gu, '')
    .toLowerCase()
    .split(/[^a-z0-9]+/u)
    .filter((w) => w.length > 0);
  const kept = words.filter((w) => !STOP_WORDS.has(w));
  const chosen = kept.length > 0 ? kept : words;
  let slug = '';
  for (const word of chosen) {
    const next = slug.length === 0 ? word : `${slug}-${word}`;
    if (next.length > MAX_SLUG_LENGTH) {
      break;
    }
    slug = next;
  }
  return slug.length > 0 ? slug : 'rule';
}

/** True when `id` is a valid rule id: lowercase ASCII words joined by single hyphens. */
export function isRuleId(id: string): boolean {
  return /^[a-z0-9]+(-[a-z0-9]+)*$/u.test(id) && id.length <= MAX_SLUG_LENGTH;
}
```

## The rule (Leadline, `features/core/rule-text.feature`)

```gherkin
@proves:slugify @proves:isRuleId @pattern:bounds
Rule: Every slug is a valid rule id
  Assumes: the text is any Unicode string
```

Pattern `bounds`: every output lies in a stated set, here the strings `isRuleId` accepts.

## Informal specification, one sentence at a time

1. Doc comment of `slugify`: the rule id is lowercase ASCII words joined by `-`, with filler words
   dropped.
2. Doc comment of `slugify`: "Fee is never negative and never exceeds the cap" becomes
   `fee-never-negative-never-exceeds-cap`.
3. Doc comment of `isRuleId`: true when `id` is lowercase ASCII words joined by single hyphens.
4. Rule: every slug is a valid rule id, that is, `isRuleId(slugify(text))` is true.
5. Assumes: the text is any Unicode string.

## Tests (the rule's scenarios, `features/step_definitions/text.steps.ts`)

| text | slug | `isRuleId(slug)` |
|---|---|---|
| `"Fee is never negative and never exceeds the cap"` | `"fee-never-negative-never-exceeds-cap"` | true |
| `"—"` | `"rule"` | true |

## Inputs and outputs

- Input: one string.
- Output: the slug, a string; and `isRuleId` of it, a boolean.

## What the source leaves unspecified

- Which Unicode version `normalize('NFKD')`, `\p{M}` and `toLowerCase()` follow: the host's. The
  rule holds whatever those three steps return, so the encoding does not model them.
- What happens to words longer than 64 units: the loop breaks on the first word that does not
  fit, so a first word longer than 64 units gives `rule`.
