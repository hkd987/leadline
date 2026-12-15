import { rmSync } from 'node:fs';
import { join } from 'node:path';
import { describe, expect, it } from 'vitest';
import { err } from '@leadline/core';
import { analyze, loadProject, locateCodeProof } from '../src/project.ts';
import { harness, pythonProject } from './harness.ts';

describe('loadProject and analyze', () => {
  it('resolves paths relative to a config in another folder', async () => {
    const h = harness();
    await h.run('init', '--languages', 'python');
    h.write('sub/leadline.json', h.read('leadline.json'));
    h.write('sub/src/x/domain/f.py', 'def f(a):\n    return a\n');
    h.write('sub/features/f.feature', 'Feature: F\n\n  @proves:f @pattern:total\n  Rule: f is total\n    Assumes: ints\n');
    const r = await h.run('status', '--config', 'sub/leadline.json', '--json');
    expect(JSON.parse(r.out)).toMatchObject({ functions: [{ symbol: 'f', file: 'src/x/domain/f.py' }] });
    const project = await loadProject(h.deps, '/nowhere/leadline.json');
    expect(project.ok).toBe(false);
  });

  it('reports unreadable features and sources, and bad or ambiguous symbols', async () => {
    const h = await pythonProject();
    h.write('features/syntax.feature', 'Scenario: no feature\n');
    h.write('src/app/domain/broken.py', 'def broken(:\n');
    h.write('src/app/domain/other/max3.py', 'def max3(a, b, c):\n    return a\n');
    h.write('features/more.feature', 'Feature: More\n\n  @proves:max3(( @pattern:total\n  Rule: bad symbol\n    Assumes: x\n');
    const r = await h.run('lint', '--json');
    const codes = (JSON.parse(r.out) as { problems: { code: string }[] }).problems.map((p) => p.code);
    expect(codes).toEqual(['feature-unreadable', 'source-unreadable', 'ambiguous-symbol', 'bad-symbol']);
    expect(r.out).toContain('@proves:max3 matches src/app/domain/max3.py#max3, src/app/domain/other/max3.py#max3; qualify it');
  });

  it('rejects entries that do not decode, sit in the wrong folder or repeat a rule', async () => {
    const h = await pythonProject();
    h.codeProof('.leadline/code-proof');
    await h.run('record', h.copyRun('max3-python', 'max3--max3-returns-largest-input'));
    const entry = h.read('.leadline/evidence/max3/max3-returns-largest-input/entry.json');
    h.write('.leadline/evidence/max3/copy/entry.json', entry);
    h.write('.leadline/evidence/max3/zz/entry.json', entry.replace('max3/max3-returns-largest-input', 'max3/zz'));
    h.write('.leadline/evidence/bad/json/entry.json', '{');
    h.write('.leadline/evidence/bad/schema/entry.json', '{"schemaVersion": 1}');
    const r = await h.run('lint', '--json');
    const messages = (JSON.parse(r.out) as { problems: { code: string; message: string }[] }).problems.map((p) => `${p.code}: ${p.message}`);
    expect(messages).toEqual([
      expect.stringMatching(/^invalid-entry: .leadline\/evidence\/bad\/json\/entry.json: /u),
      expect.stringMatching(/^invalid-entry: .leadline\/evidence\/bad\/schema\/entry.json: /u),
      'invalid-entry: .leadline/evidence/max3/copy/entry.json: evidencePath is .leadline/evidence/max3/max3-returns-largest-input, but the entry is in .leadline/evidence/max3/copy',
      'invalid-entry: .leadline/evidence/max3/zz/entry.json: a second entry for max3#max3-returns-largest-input',
    ]);
  });

  it('hashes the call closure, including callees in other files', async () => {
    const h = await pythonProject();
    h.write('src/app/domain/max3.py', 'def max3(a, b, c):\n    return pick(pick(a, b), c)\n');
    h.write('src/app/domain/pick.py', 'def pick(a, b):\n    return a if a >= b else b\n');
    h.write('features/helpers.feature', `${h.read('features/helpers.feature')}\n  @proves:max3 @proves:pick @pattern:bounds\n  Rule: max3 and pick agree\n    Assumes: ints\n`);
    const project = await loadProject(h.deps, undefined);
    const analysis = project.ok ? await analyze(project.value, h.deps) : project;
    expect(analysis.ok && analysis.value.resolved.get('max3#max3-returns-largest-input')?.files).toEqual(['src/app/domain/max3.py', 'src/app/domain/pick.py']);
    expect(analysis.ok && [...analysis.value.resolved.keys()]).toEqual([
      'max3#max3-returns-largest-input',
      'slot#slot-defined-for-every-name',
      'max3#max3-pick-agree',
    ]);
  });

  it('skips rules whose further @proves symbols do not resolve', async () => {
    const h = await pythonProject();
    h.write('features/helpers.feature', `${h.read('features/helpers.feature')}\n  @proves:max3 @proves:nope @pattern:bounds\n  Rule: max3 and nope agree\n    Assumes: ints\n`);
    const r = await h.run('status', '--json');
    expect(JSON.parse(r.out)).toMatchObject({ summary: { unresolved: 1 } });
  });

  it('reports files that disappear while it reads them', async () => {
    const h = await pythonProject();
    h.codeProof('.leadline/code-proof');
    await h.run('record', h.copyRun('max3-python', 'max3--max3-returns-largest-input'));
    const real = h.deps.fileSystem;
    h.deps = {
      ...h.deps,
      fileSystem: (root) => {
        const fs = real(root);
        return { ...fs, readText: (path) => (/(feature|\.py|entry\.json)$/u.test(path) ? Promise.resolve(err({ path, message: 'gone' })) : fs.readText(path)) };
      },
    };
    const r = await h.run('lint', '--json');
    const messages = (JSON.parse(r.out) as { problems: { message: string }[] }).problems.map((p) => p.message);
    expect(messages).toEqual([
      'features/helpers.feature: gone',
      'src/app/domain/max3.py: gone',
      'src/app/domain/slot.py: gone',
      '.leadline/evidence/max3/max3-returns-largest-input/entry.json: gone',
    ]);
  });

  it('exits 2 when the grammars cannot load', async () => {
    const h = await pythonProject();
    h.deps = { ...h.deps, indexer: () => Promise.resolve(err('Leadline cannot find its tree-sitter grammars; the installation is incomplete.')) };
    expect(await h.run('lint')).toMatchObject({ code: 2, err: 'Leadline cannot find its tree-sitter grammars; the installation is incomplete.' });
  });
});

describe('locateCodeProof', () => {
  it('looks in the project, then the installed skills, and needs HOME for those', async () => {
    const h = await pythonProject();
    rmSync(join(h.root, '.leadline/code-proof'), { recursive: true });
    const project = await loadProject(h.deps, undefined);
    if (!project.ok) {
      throw new Error(project.error);
    }
    expect(await locateCodeProof(h.deps, project.value, undefined)).toEqual({ ok: true, value: undefined });
    const dir = h.codeProof('home/.agents/skills/code-proof');
    h.fakes.head = (d) => (d === dir ? 'abc' : undefined);
    expect(await locateCodeProof(h.deps, project.value, undefined)).toEqual({
      ok: true,
      value: { dir, breeze: `${dir}/skills/code-proof/breeze`, commit: 'abc' },
    });
    expect(await locateCodeProof({ ...h.deps, env: {} }, project.value, undefined)).toEqual({ ok: true, value: undefined });
  });
});
