Feature: Evidence states and the CI verdict
  Leadline pairs each rule with its evidence, gives the pair one state, and
  folds the states into the verdict that CI reports.

  @proves:classifyEntry @pattern:total
  Rule: Every observation yields exactly one state
    Assumes: hashes are compared as opaque strings
    Assumes: an observation is a rule with optional current hashes, optional evidence and a re-check result, or orphaned evidence

    Scenario: a rule without evidence is missing
      Given a rule whose function resolves
      And no evidence for the rule
      When Leadline classifies the rule
      Then the state is "missing"

    Scenario: evidence recorded before the function changed is stale
      Given a rule whose function resolves
      And proved evidence for an older version of the function
      When Leadline classifies the rule
      Then the state is "stale"

    Scenario: fresh evidence that fails the re-check
      Given a rule whose function resolves
      And proved evidence for the current function
      And the re-check failed
      When Leadline classifies the rule
      Then the state is "recheck-failed"

  @proves:evaluatePolicy @pattern:monotonic
  Rule: Adding a failing verdict never turns a failing check into a pass
    Assumes: each verdict is 0 (pass), 1 (warn) or 2 (fail)

    Scenario: one failure fails the check
      Given the verdicts "pass, pass, fail"
      Then the check verdict is "fail"

    Scenario: more verdicts never lower the verdict
      Given the verdicts "warn, fail"
      When the verdict "pass" is added
      Then the check verdict is "fail"

  @proves:summarize @pattern:conservation
  Rule: The counts per state sum to the number of entries
    Assumes: every state is one of the eight Leadline states

    Scenario: a mixed project
      Given the states "proved, proved, stale, missing, orphaned"
      When Leadline summarizes them
      Then the counts sum to 5
      And 2 are "proved"

  @proves:staleReasons @pattern:conservation
  Rule: Stale evidence gets one reason for each hash that changed
    Assumes: hashes are compared as opaque strings

    Scenario: both hashes changed
      Given evidence recorded with the source hash "sha256:a" and the rule hash "sha256:r"
      When the current hashes are "sha256:b" and "sha256:s"
      Then the evidence has 2 stale reasons

  @proves:assess @pattern:conservation
  Rule: Every rule and every entry without a rule is assessed exactly once
    Assumes: no two rules share a key, and no two entries share a key
    Assumes: hashes are compared as opaque strings

    Scenario: a missing rule, a proved rule and an orphan
      Given rules "fee#a" and "fee#b", and proved evidence for "fee#b" and "old#c"
      When Leadline assesses them
      Then the assessments are "fee#a missing, fee#b proved, old#c orphaned"

  @proves:verdictFor @pattern:monotonic
  Rule: Enforced mode never gives a lighter verdict than advisory mode
    Assumes: the state is one of the eight Leadline states

    Scenario: missing evidence
      Then a "missing" rule gets "warn" in advisory mode and "fail" in enforced mode

  @proves:verdictName @pattern:total
  Rule: Each verdict has a name of its own
    Assumes: each verdict is 0 (pass), 1 (warn) or 2 (fail)

    Scenario: the three verdicts
      Then the verdicts 0, 1 and 2 are named "pass", "warn" and "fail"
