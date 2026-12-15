Feature: Results and JSON values
  The core returns every failure as a value, and decodes the JSON an adapter reads
  with a reader that collects one error per failed check.

  @proves:ok @proves:err @pattern:round-trip
  Rule: A result keeps the value or error it wraps
    Assumes: the value and the error are any values

    Scenario: a success keeps its value
      When the value "42" is wrapped as a success
      Then the result is a success holding "42"

    Scenario: a failure keeps its error
      When the error "no such file" is wrapped as a failure
      Then the result is a failure holding "no such file"

  @proves:isObject @pattern:total
  Rule: Only objects that are neither null nor arrays count as JSON objects
    Assumes: the value is any JSON value

    Scenario: one value of each kind
      Then isObject accepts exactly the objects among these JSON values:
        | value    | object |
        | {}       | yes    |
        | {"a": 1} | yes    |
        | null     | no     |
        | []       | no     |
        | "text"   | no     |
        | 3        | no     |
        | true     | no     |

  @proves:reader @pattern:total
  Rule: Each read returns a value or records exactly one error, unless an optional field is absent
    Assumes: the object is parsed JSON, so no field holds undefined
    Assumes: the field path is any string, and no key names a property every object inherits, such as toString or __proto__

    Scenario: a valid field and an invalid one
      Given the JSON object '{"name": "fee", "count": -1}'
      When the reader reads "name" as a string and "count" as an integer of at least 0
      Then the reads return "fee" and nothing
      And the reader records the error "count: must be an integer of at least 0"

    Scenario: an absent optional field
      Given the JSON object '{}'
      When the reader reads "note" as an optional string
      Then the read returns nothing and the reader records no error
