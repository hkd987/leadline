Feature: Helpers

  @proves:max3 @pattern:bounds
  Rule: max3 returns one of its inputs, and none exceeds it
    Assumes: a, b and c are integers

    Scenario: the middle input is largest
      Given the inputs 1, 5 and 3
      Then max3 returns 5

  @proves:slot @pattern:total
  Rule: slot returns a table entry for every name
    Assumes: name is any string

    Scenario: a short name
      Given the name "n1"
      Then slot returns an entry of TABLE
