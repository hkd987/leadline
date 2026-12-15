Feature: Fees

  @proves:Fees.calculateFee @pattern:bounds
  Rule: The fee is never negative and never exceeds the cap
    Assumes: capCents is zero or greater

    Scenario: an overdrawn account pays nothing
      Given a balance of -500 cents and a cap of 1000 cents
      Then the fee is 0 cents

  @proves:Fees.lateFee(int) @pattern:monotonic
  Rule: Paying later never costs less
    Assumes: daysLate is between 0 and 365

    Scenario: a week late costs more than a day late
      Given one payment 1 day late and one 7 days late
      Then the second fee is at least the first

  @proves:Fees.lateFee(int,int) @pattern:bounds
  Rule: The capped late fee never exceeds the cap
    Assumes: daysLate is zero or greater
    Assumes: capCents is zero or greater

    Scenario: a long delay hits the cap
      Given a payment 1000 days late and a cap of 2000 cents
      Then the fee is 2000 cents

  @proves:Fees.lateFee(int,int) @pattern:bounds
  Rule: The capped late fee is never negative
    Assumes: daysLate is zero or greater
    Assumes: capCents is zero or greater

    Scenario: on time
      Given a payment 0 days late and a cap of 2000 cents
      Then the fee is 0 cents
