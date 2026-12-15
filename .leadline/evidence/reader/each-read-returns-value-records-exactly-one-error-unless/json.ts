/** A JSON value, as read from or written to disk by an adapter. */
export type Json = null | boolean | number | string | readonly Json[] | { readonly [key: string]: Json };
export type JsonObject = Readonly<Record<string, Json>>;

export function isObject(value: unknown): value is JsonObject {
  return typeof value === 'object' && value !== null && !Array.isArray(value);
}

/** Collects decode errors for one object, each prefixed with the field path. */
export interface Reader {
  readonly errors: string[];
  string(key: string): string | undefined;
  optionalString(key: string): string | undefined;
  oneOf<T extends string>(key: string, allowed: readonly T[]): T | undefined;
  integer(key: string, min: number): number | undefined;
  optionalNumber(key: string, min: number): number | undefined;
  object(key: string): JsonObject | undefined;
  optionalObject(key: string): JsonObject | undefined;
  stringArray(key: string): readonly string[] | undefined;
  onlyKeys(allowed: readonly string[]): void;
}

export function reader(value: JsonObject, at: string): Reader {
  const errors: string[] = [];
  const here = (key: string): string => (at === '' ? key : `${at}.${key}`);
  /** Records an error for `key` when `valid` is false, and returns `valid`. */
  function check(key: string, valid: boolean, what: string): boolean {
    if (!valid) {
      errors.push(`${here(key)}: ${what}`);
    }
    return valid;
  }
  function optionalString(key: string): string | undefined {
    const v = value[key];
    return v === undefined ? undefined : check(key, typeof v === 'string' && v.length > 0, 'must be a non-empty string') ? (v as string) : undefined;
  }
  function optionalObject(key: string): JsonObject | undefined {
    const v = value[key];
    return v === undefined ? undefined : check(key, isObject(v), 'must be an object') ? (v as JsonObject) : undefined;
  }
  return {
    errors,
    optionalString,
    optionalObject,
    string: (key) => (check(key, key in value, 'is required') ? optionalString(key) : undefined),
    object: (key) => (check(key, key in value, 'is required') ? optionalObject(key) : undefined),
    oneOf: <T extends string>(key: string, allowed: readonly T[]): T | undefined => {
      const v = value[key];
      return check(key, (allowed as readonly unknown[]).includes(v), `must be one of: ${allowed.join(', ')}`) ? (v as T) : undefined;
    },
    integer: (key, min) => {
      const v = value[key];
      return check(key, typeof v === 'number' && Number.isInteger(v) && v >= min, `must be an integer of at least ${min}`) ? (v as number) : undefined;
    },
    optionalNumber: (key, min) => {
      const v = value[key];
      return v === undefined
        ? undefined
        : check(key, typeof v === 'number' && Number.isFinite(v) && v >= min, `must be a number of at least ${min}`)
          ? (v as number)
          : undefined;
    },
    stringArray: (key) => {
      const v = value[key];
      const valid = Array.isArray(v) && v.length > 0 && v.every((s) => typeof s === 'string' && s.length > 0);
      return check(key, valid, 'must be a non-empty list of non-empty strings') ? (v as readonly string[]) : undefined;
    },
    onlyKeys: (allowed) => {
      for (const key of Object.keys(value).sort()) {
        if (!allowed.includes(key)) {
          errors.push(`${here(key)}: is not a known field`);
        }
      }
    },
  };
}
