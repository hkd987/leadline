Feature: Rules from feature files
  Leadline reads each provable rule once, keys it by symbol and rule id, and hashes
  everything that changes what it claims.

  @proves:readRules @pattern:bounds
  Rule: No two rules read from the feature files share a symbol and rule id
    Assumes: the feature files are any parsed Gherkin documents

    Scenario: the same rule in two feature files
      Given two feature files that both hold the rule "The fee is never negative" tagged "@proves:calculateFee @pattern:bounds"
      When Leadline reads their rules
      Then it reads 1 rule and reports the error "duplicate-rule"

  @proves:ruleKey @pattern:round-trip
  Rule: A rule key gives back its symbol and rule id
    Assumes: the rule id holds no "#"

    Scenario: a Java overload
      When the key for "Fees.lateFee(int)" and "late-fee-never-decreases" is made
      Then the key is "Fees.lateFee(int)#late-fee-never-decreases"

  @proves:ruleHashInput @pattern:round-trip
  Rule: The hash input of a rule gives back its pattern, symbols, text and Assumes lines
    Assumes: each symbol is non-empty and holds no white space
    Assumes: the rule text and the Assumes lines hold no line break

    Scenario: rewording a rule changes its hash input
      Given the rule "The fee is never negative" proving "calculateFee" with the pattern "bounds"
      When its text becomes "The fee is never below zero"
      Then its hash input changes
