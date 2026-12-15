import type { Location, Pattern, Problem, Rule } from './model.ts';
import { PATTERNS } from './model.ts';
import { isRuleId, normalizeRuleText, parseAssumes, slugify } from './text.ts';

/** The parts of a Gherkin document Leadline reads, as the parser port delivers them. */
export interface ParsedTag {
  readonly name: string;
  readonly line: number;
}

export interface ParsedScenario {
  readonly name: string;
  readonly line: number;
}

export interface ParsedRule {
  readonly name: string;
  readonly line: number;
  readonly tags: readonly ParsedTag[];
  readonly description: string;
  readonly scenarios: readonly ParsedScenario[];
}

export interface ParsedFeature {
  readonly file: string;
  readonly tags: readonly ParsedTag[];
  readonly rules: readonly ParsedRule[];
}

export interface RuleSet {
  readonly rules: readonly Rule[];
  readonly problems: readonly Problem[];
}

const PROVES = '@proves:';
const PATTERN = '@pattern:';
const ID = '@id:';

function tagValues(tags: readonly ParsedTag[], prefix: string): readonly string[] {
  return tags.filter((t) => t.name.startsWith(prefix)).map((t) => t.name.slice(prefix.length));
}

function isPattern(name: string): name is Pattern {
  return (PATTERNS as readonly string[]).includes(name);
}

function error(code: string, message: string, location: Location): Problem {
  return { severity: 'error', code, message, location };
}

function readRule(feature: ParsedFeature, parsed: ParsedRule): { rule?: Rule; problems: readonly Problem[] } {
  const location: Location = { file: feature.file, line: parsed.line };
  const ruleProves = tagValues(parsed.tags, PROVES);
  // A rule-level tag is the convention; a feature-level tag is the fallback for runners without rule tags.
  const proves = ruleProves.length > 0 ? ruleProves : tagValues(feature.tags, PROVES);
  const [symbol, ...alsoProves] = proves;
  if (symbol === undefined) {
    return { problems: [] };
  }
  const problems: Problem[] = [];
  if (proves.some((s) => s.length === 0)) {
    problems.push(error('empty-proves', 'A @proves tag names no symbol.', location));
  }
  const text = normalizeRuleText(parsed.name);
  if (text.length === 0) {
    problems.push(error('empty-rule', 'A provable rule needs a statement on its Rule: line.', location));
  }
  const patterns = tagValues(parsed.tags, PATTERN);
  const [patternName] = patterns;
  if (patternName === undefined) {
    problems.push(error('missing-pattern', `Rule "${text}" has no @pattern tag; use one of: ${PATTERNS.join(', ')}.`, location));
  } else if (patterns.length > 1) {
    problems.push(error('several-patterns', `Rule "${text}" has more than one @pattern tag.`, location));
  } else if (!isPattern(patternName)) {
    problems.push(error('unknown-pattern', `Unknown pattern "${patternName}"; use one of: ${PATTERNS.join(', ')}.`, location));
  }
  const ids = tagValues(parsed.tags, ID);
  const [explicitId] = ids;
  if (ids.length > 1) {
    problems.push(error('several-ids', `Rule "${text}" has more than one @id tag.`, location));
  } else if (explicitId !== undefined && !isRuleId(explicitId)) {
    problems.push(error('bad-id', `@id:${explicitId} must be lowercase words joined by hyphens.`, location));
  }
  const assumes = parseAssumes(parsed.description);
  if (assumes.length === 0) {
    problems.push({ severity: 'warning', code: 'no-assumes', message: `Rule "${text}" has no Assumes: line.`, location });
  }
  if (problems.some((p) => p.severity === 'error') || patternName === undefined || !isPattern(patternName)) {
    return { problems };
  }
  const rule: Rule = {
    symbol,
    alsoProves,
    ruleId: explicitId ?? slugify(text),
    pattern: patternName,
    text,
    assumes,
    scenarios: parsed.scenarios.map((s) => normalizeRuleText(s.name)),
    location,
  };
  return { rule, problems };
}

/** Reads every provable rule from parsed feature files, with the problems found on the way. */
export function readRules(features: readonly ParsedFeature[]): RuleSet {
  const rules: Rule[] = [];
  const problems: Problem[] = [];
  const seen = new Map<string, Location>();
  for (const feature of features) {
    for (const parsed of feature.rules) {
      const read = readRule(feature, parsed);
      problems.push(...read.problems);
      if (read.rule === undefined) {
        continue;
      }
      const key = ruleKey(read.rule);
      const first = seen.get(key);
      if (first === undefined) {
        seen.set(key, read.rule.location);
        rules.push(read.rule);
      } else {
        problems.push(
          error(
            'duplicate-rule',
            `Rule id "${read.rule.ruleId}" for ${read.rule.symbol} is already used at ${first.file}:${first.line}; add an @id tag.`,
            read.rule.location,
          ),
        );
      }
    }
  }
  return { rules, problems };
}

/** The key that pairs a rule with its evidence: primary symbol and rule id. */
export function ruleKey(rule: { readonly symbol: string; readonly ruleId: string }): string {
  return `${rule.symbol}#${rule.ruleId}`;
}

/**
 * The text a rule hash is computed over: everything that changes the claim. A change
 * to any of it makes existing evidence stale.
 */
export function ruleHashInput(rule: Rule): string {
  return [
    `pattern: ${rule.pattern}`,
    `proves: ${[rule.symbol, ...rule.alsoProves].join(' ')}`,
    `rule: ${rule.text}`,
    ...rule.assumes.map((a) => `assumes: ${a}`),
  ].join('\n');
}
