Feature: Rule text
  A rule's text feeds its hash, so cosmetic edits must not make evidence stale.

  @proves:normalizeRuleText @pattern:idempotent
  Rule: Normalizing normalized rule text changes nothing
    Assumes: the text is any Unicode string
    Assumes: String.prototype.normalize follows Unicode NFC, which leaves normalized text unchanged

    Scenario: spacing collapses once
      Given the rule text "  The fee   is never    negative  "
      When it is normalized twice
      Then both results are "The fee is never negative"

  @proves:slugify @proves:isRuleId @pattern:bounds
  Rule: Every slug is a valid rule id
    Assumes: the text is any Unicode string

    Scenario: the spec's example
      When the rule text "Fee is never negative and never exceeds the cap" is slugged
      Then the slug is "fee-never-negative-never-exceeds-cap", a valid rule id

    Scenario: text without letters or digits
      When the rule text "—" is slugged
      Then the slug is "rule", a valid rule id

  @proves:parseAssumes @pattern:bounds
  Rule: Each Assumes line comes out trimmed, single-spaced and not empty
    Assumes: the rule description is any string

    Scenario: prefixes in any case, spacing collapsed, empty lines dropped
      Given the rule description:
        """
        Assumes:   capCents  is zero or greater
          assumes: the balance is whole
        ASSUMES:
        The fee is monthly
        """
      Then the Assumes lines are "capCents is zero or greater" and "the balance is whole"

  @proves:unquotedRuleLines @pattern:monotonic
  Rule: Adding lines to a text never adds an unquoted rule line
    Assumes: the added lines follow a line break
    Assumes: the text, the rule text and the Assumes lines are any strings
    Assumes: String.prototype.normalize follows Unicode NFC, which leaves a carriage return ending a line in place

    Scenario: quoting the Assumes line too
      Given a rule "The fee is never negative" that assumes "the cap is set"
      When the text quotes only "Rule: The fee is never negative"
      Then the unquoted rule lines are "Assumes: the cap is set"
      When the text also quotes "Assumes: the cap is set"
      Then no rule line is unquoted
