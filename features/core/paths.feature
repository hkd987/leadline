Feature: Evidence and run paths
  Evidence for a rule lives in a folder named after its symbol and rule id, and the
  name of a Breeze run's folder says which rule the run is for.

  @proves:symbolDir @pattern:bounds
  Rule: Symbol folder names hold only ASCII letters, digits, dots, underscores and hyphens
    Assumes: the symbol is any string

    Scenario: a Java overload
      When the symbol "Fees.lateFee(int,int)" becomes a folder name
      Then the folder name is "Fees.lateFee_int_int_"

  @proves:evidencePath @pattern:bounds
  Rule: Evidence paths lie in the evidence folder and end with the rule id
    Assumes: the symbol is not ".."
    Assumes: the rule id is lowercase ASCII words joined by single hyphens

    Scenario: the spec's example
      When the evidence path for "calculateFee" and "fee-never-negative-never-exceeds-cap" is made
      Then the evidence path is ".leadline/evidence/calculateFee/fee-never-negative-never-exceeds-cap"

  @proves:runName @proves:parseRunName @pattern:round-trip
  Rule: Parsing a run name gives back its symbol folder and rule id
    Assumes: the symbol is not empty
    Assumes: the rule id is lowercase ASCII words joined by single hyphens

    Scenario: a run for a Java overload
      When the run name for "Fees.lateFee(int)" and "late-fee-never-decreases" is parsed
      Then the symbol folder is "Fees.lateFee_int_" and the rule id is "late-fee-never-decreases"
