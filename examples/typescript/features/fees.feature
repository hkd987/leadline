Feature: Advisory fees

  @proves:calculateFee @pattern:bounds
  Rule: The fee is never negative and never exceeds the cap
    Assumes: balanceCents and capCents are safe integers
    Assumes: capCents is zero or greater

    Scenario: an overdrawn account pays nothing
      Given a balance of -500 cents and a cap of 1000 cents
      Then the fee is 0 cents

    Scenario: a large balance hits the cap
      Given a balance of 10000000 cents and a cap of 1000 cents
      Then the fee is 1000 cents

  @proves:splitEvenly @pattern:conservation
  Rule: The shares sum to the amount
    Assumes: amountCents is a safe integer, zero or greater
    Assumes: parts is a positive safe integer

    Scenario: three ways
      Given 100 cents split 3 ways
      Then the shares are 34, 33 and 33
