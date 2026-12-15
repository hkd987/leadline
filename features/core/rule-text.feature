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
