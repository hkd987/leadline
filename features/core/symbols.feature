Feature: Symbol references
  A @proves tag names a function. Leadline finds the one declaration it means, and
  every function that declaration calls.

  @proves:parseSymbolRef @pattern:bounds
  Rule: Each part of a parsed symbol reference is non-empty and holds no dot or parenthesis
    Assumes: the reference is any string

    Scenario: a Java overload
      When the symbol reference "Fees.lateFee(int, int)" is parsed
      Then its parts are "Fees, lateFee" and its signature is "int, int"

  @proves:matchSymbol @pattern:total
  Rule: A reference resolves only when exactly one declaration matches it
    Assumes: declaration paths and parameter types are compared as opaque strings

    Scenario: an overloaded method needs its signature
      Given the declarations "Fees.lateFee(int)" and "Fees.lateFee(int,int)"
      Then the reference "lateFee" is ambiguous
      And the reference "lateFee(int)" resolves to "Fees.lateFee(int)"
      And the reference "fee" matches nothing

  @proves:callClosure @pattern:bounds
  Rule: The call closure is exactly the roots and the functions they reach through calls
    Assumes: function ids are compared as opaque strings

    Scenario: a chain with a cycle
      Given the calls "a -> b, b -> c, c -> b, d -> a"
      Then the call closure of "a" is "a, b, c"
