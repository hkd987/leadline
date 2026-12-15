export const LEADLINE_DIR = '.leadline';
export const EVIDENCE_DIR = '.leadline/evidence';
export const ENTRY_FILE = 'entry.json';

/** A symbol as a directory name: characters outside `A-Z a-z 0-9 . _ -` become `_`. */
export function symbolDir(symbol: string): string {
  return symbol.replace(/[^A-Za-z0-9._-]/gu, '_');
}

/** Where the evidence for one rule lives, relative to the config file's folder. */
export function evidencePath(symbol: string, ruleId: string): string {
  return `${EVIDENCE_DIR}/${symbolDir(symbol)}/${ruleId}`;
}

const RUN_SEPARATOR = '--';

/** The Breeze run name the skill uses for one rule, so `record` can tell which rule a run is for. */
export function runName(symbol: string, ruleId: string): string {
  return `${symbolDir(symbol)}${RUN_SEPARATOR}${ruleId}`;
}

/** Splits a run name made by `runName`. Rule ids never contain `--`, so the last separator splits. */
export function parseRunName(name: string): { readonly symbolDir: string; readonly ruleId: string } | undefined {
  const at = name.lastIndexOf(RUN_SEPARATOR);
  if (at <= 0 || at + RUN_SEPARATOR.length >= name.length) {
    return undefined;
  }
  return { symbolDir: name.slice(0, at), ruleId: name.slice(at + RUN_SEPARATOR.length) };
}
