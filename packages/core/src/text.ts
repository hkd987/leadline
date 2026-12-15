const WHITESPACE = /\s+/gu;

/**
 * Canonical form of rule text: Unicode NFC, runs of whitespace collapsed to one
 * space, no leading or trailing space. Normalizing normalized text changes nothing.
 */
export function normalizeRuleText(text: string): string {
  return text.normalize('NFC').replace(WHITESPACE, ' ').trim();
}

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

const ASSUMES = /^assumes:\s*/iu;

/** The `Assumes:` lines of a rule description, normalized and without the prefix. */
export function parseAssumes(description: string): readonly string[] {
  return description
    .split(/\r?\n/u)
    .map((line) => line.trim())
    .filter((line) => ASSUMES.test(line))
    .map((line) => normalizeRuleText(line.replace(ASSUMES, '')))
    .filter((line) => line.length > 0);
}

const QUOTED_LINE = /^(?:[>*-]\s*)*(?:(rule)|assumes):\s*/iu;

/**
 * The rule's `Rule:` and `Assumes:` lines, as they read now, that `text` does not quote. A line is
 * quoted when some line of `text`, normalized and without a leading `>`, `-` or `*`, is the same
 * line with its `Rule:` or `Assumes:` prefix. A run whose INPUT.md misses one was made for other
 * wording, or never quoted the rule.
 */
export function unquotedRuleLines(text: string, rule: { readonly text: string; readonly assumes: readonly string[] }): readonly string[] {
  const quoted = new Set(
    text.split(/\r?\n/u).flatMap((raw) => {
      const line = normalizeRuleText(raw);
      const prefix = QUOTED_LINE.exec(line);
      return prefix === null ? [] : [`${prefix[1] === undefined ? 'Assumes' : 'Rule'}: ${line.slice(prefix[0].length)}`];
    }),
  );
  return [`Rule: ${rule.text}`, ...rule.assumes.map((a) => `Assumes: ${a}`)].filter((line) => !quoted.has(line));
}
