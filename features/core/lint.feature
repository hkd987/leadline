Feature: Lint for tagged functions
  Leadline proves pure, synchronous domain functions, so lint flags the tagged
  functions that are not, and the exported ones that no rule proves.

  @proves:resolveRelative @pattern:bounds
  Rule: A resolved import path holds no . or .. segment
    Assumes: the importing file's path holds no . or .. segment
    Assumes: the specifier is any string

    Scenario: up one folder and down another
      When the import "./../adapters/db" is resolved from "src/domain/fees/fee.ts"
      Then the resolved path is "src/domain/adapters/db"

  @proves:adapterImport @pattern:total
  Rule: A relative import is flagged exactly when its file is outside the domain globs
    Assumes: a relative import starts with a dot, and Java imports never do
    Assumes: the domain globs say yes or no for each path

    Scenario: TypeScript imports
      Given the domain is the folder "src/domain"
      Then the import "./money" from "src/domain/fee.ts" is not flagged
      And the import "../adapters/db" from "src/domain/fee.ts" is flagged

  @proves:lintFunctions @pattern:total @id:lint-warns-exactly-when-function-impure-or-short-of-rules
  Rule: Lint warns about a tagged function exactly when it is async, nondeterministic, imports an adapter or has too few rules
    Assumes: whether an import ties a function to an adapter is a yes or no for each import

    Scenario: an async function with one rule
      Given the tagged function "fee" is async and has 1 rule, with at least 2 asked for
      When lint checks it
      Then lint warns "async-function" and "too-few-rules"

  @proves:unprovedExports @pattern:total @id:exported-function-reported-when-no-rule-proves-it
  Rule: An exported domain function is reported exactly when the scope is exported and no rule proves it
    Assumes: function ids are compared as opaque strings

    Scenario: one exported function without a rule
      Given the exported functions "fee#calculateFee" and "fee#splitEvenly", and the private function "fee#helper"
      And a rule proves "fee#calculateFee"
      Then with the scope "exported" only "fee#splitEvenly" is reported
      And with the scope "tagged" nothing is reported
