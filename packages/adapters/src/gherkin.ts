import { AstBuilder, GherkinClassicTokenMatcher, Parser } from '@cucumber/gherkin';
import type { ParsedFeature, ParsedRule, Result } from '@leadline/core';
import { err, ok } from '@leadline/core';
import type { FeatureParser } from '@leadline/ports';
import { IdGenerator } from '@cucumber/messages';
import type { Rule, Tag } from '@cucumber/messages';

const tags = (list: readonly Tag[]) => list.map((t) => ({ name: t.name, line: t.location.line }));

function rule(r: Rule): ParsedRule {
  return {
    name: r.name,
    line: r.location.line,
    tags: tags(r.tags),
    description: r.description,
    scenarios: r.children.flatMap((c) => (c.scenario === undefined ? [] : [{ name: c.scenario.name, line: c.scenario.location.line }])),
  };
}

/** Parses feature files with Cucumber's own Gherkin parser. */
export const cucumberGherkin: FeatureParser = {
  parse(file, text): Result<ParsedFeature, string> {
    const parser = new Parser(new AstBuilder(IdGenerator.incrementing()), new GherkinClassicTokenMatcher());
    try {
      const feature = parser.parse(text).feature;
      if (feature === undefined) {
        return ok({ file, tags: [], rules: [] });
      }
      return ok({
        file,
        tags: tags(feature.tags),
        rules: feature.children.flatMap((c) => (c.rule === undefined ? [] : [rule(c.rule)])),
      });
    } catch (e) {
      // The Gherkin parser throws only Error subclasses.
      return err(`${file}: ${(e as Error).message}`);
    }
  },
};
