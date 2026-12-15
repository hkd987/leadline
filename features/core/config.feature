Feature: Configuration
  leadline.json says where the features and the domain code are, which code-proof
  commit checks the proofs, and how strict CI is.

  @proves:encodeConfig @proves:decodeConfig @pattern:round-trip
  Rule: Decoding an encoded config returns the original config
    Assumes: the config is well formed: schemaVersion 1, a non-empty code-proof commit, a known mode and scope, and non-empty lists of non-empty strings for the features and for each language it names, with at least one language
    Assumes: minRulesPerFunction and budgetMinutesPerRule are integers of at least 1

    Scenario: a config for two languages survives a write and a read
      Given the default config for "typescript, python" pinned to "cfc4616"
      When the config is encoded to JSON text and decoded again
      Then the decoded config equals the original

  @proves:defaultConfig @pattern:total
  Rule: The default config for any languages passes validation
    Assumes: at least one language is given, and each is typescript, java or python
    Assumes: the code-proof commit is a non-empty string

    Scenario: a Java project
      Given the default config for "java" pinned to "cfc4616"
      When the config is encoded to JSON text and decoded again
      Then the config decodes without errors
