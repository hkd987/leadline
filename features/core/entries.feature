Feature: Manifest entries
  Each rule's evidence is described by one entry.json, written by
  "leadline record" and read back by every other command.

  @proves:encodeEntry @proves:decodeEntry @pattern:round-trip
  Rule: Decoding an encoded entry returns the original entry
    Assumes: the entry is well formed: non-empty strings, a known language, pattern, result and lane, and schemaVersion 1
    Assumes: a duration, when present, is a finite number of at least 0

    Scenario: a proved entry survives a write and a read
      Given a proved entry for "calculateFee"
      When it is encoded to JSON text and decoded again
      Then the decoded entry equals the original

    Scenario: a refuted entry keeps its counterexample
      Given a refuted entry for "slot" with the counterexample "slot('n2')"
      When it is encoded to JSON text and decoded again
      Then the decoded entry equals the original
