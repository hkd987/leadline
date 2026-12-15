// Steps for features/core/results.feature: results and the JSON reader.
import assert from 'node:assert/strict';
import type { DataTable } from '@cucumber/cucumber';
import { Before, Given, Then, When } from '@cucumber/cucumber';
import type { JsonObject, Reader } from '../../packages/core/src/index.ts';
import { err, isObject, ok, reader } from '../../packages/core/src/index.ts';

let result: unknown;
let json: JsonObject = {};
let read: Reader | undefined;
let reads: unknown[] = [];

Before(() => {
  result = undefined;
  json = {};
  read = undefined;
  reads = [];
});

When('the value {string} is wrapped as a success', (value: string) => {
  result = ok(value);
});
Then('the result is a success holding {string}', (value: string) => {
  assert.deepEqual(result, { ok: true, value });
});
When('the error {string} is wrapped as a failure', (error: string) => {
  result = err(error);
});
Then('the result is a failure holding {string}', (error: string) => {
  assert.deepEqual(result, { ok: false, error });
});

Then('isObject accepts exactly the objects among these JSON values:', (table: DataTable) => {
  for (const row of table.hashes()) {
    assert.equal(isObject(JSON.parse(row['value'] ?? '') as unknown), row['object'] === 'yes', row['value']);
  }
});

Given('the JSON object {string}', (text: string) => {
  json = JSON.parse(text) as JsonObject;
});
When('the reader reads {string} as a string and {string} as an integer of at least {int}', (a: string, b: string, min: number) => {
  read = reader(json, '');
  reads = [read.string(a), read.integer(b, min)];
});
When('the reader reads {string} as an optional string', (key: string) => {
  read = reader(json, '');
  reads = [read.optionalString(key)];
});
Then('the reads return {string} and nothing', (value: string) => {
  assert.deepEqual(reads, [value, undefined]);
});
Then('the reader records the error {string}', (error: string) => {
  assert.deepEqual(read?.errors, [error]);
});
Then('the read returns nothing and the reader records no error', () => {
  assert.deepEqual(reads, [undefined]);
  assert.deepEqual(read?.errors, []);
});
