// Steps for features/core/config.feature: writing and reading leadline.json.
import assert from 'node:assert/strict';
import { Before, Given, Then, When } from '@cucumber/cucumber';
import type { Config, Language, Result } from '../../packages/core/src/index.ts';
import { decodeConfig, defaultConfig, encodeConfig } from '../../packages/core/src/index.ts';

let config: Config | undefined;
let decoded: Result<Config, readonly string[]> | undefined;

Before(() => {
  config = undefined;
  decoded = undefined;
});

Given('the default config for {string} pinned to {string}', (languages: string, commit: string) => {
  config = defaultConfig(languages.split(',').map((l) => l.trim() as Language), commit);
});
When('the config is encoded to JSON text and decoded again', () => {
  assert.ok(config);
  decoded = decodeConfig(JSON.parse(JSON.stringify(encodeConfig(config))) as unknown);
});
Then('the decoded config equals the original', () => {
  assert.deepEqual(decoded, { ok: true, value: config });
});
Then('the config decodes without errors', () => {
  assert.equal(decoded?.ok, true, decoded?.ok === false ? decoded.error.join('; ') : '');
});
