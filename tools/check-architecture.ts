// Checks the Nx project graph and package manifests against architecture.json,
// the single source of truth for package layering. Exits 1 on any violation.
import { execFileSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';

interface Layer {
  readonly packages: readonly string[];
  readonly mayImport: readonly string[];
  readonly thirdParty: boolean;
  readonly nodeBuiltins: boolean;
}

interface Graph {
  readonly graph: {
    readonly nodes: Record<string, { readonly data: { readonly root: string; readonly tags?: readonly string[] } }>;
    readonly dependencies: Record<string, readonly { readonly target: string }[]>;
  };
}

const root = join(import.meta.dirname, '..');
const architecture = JSON.parse(readFileSync(join(root, 'architecture.json'), 'utf8')) as { layers: Record<string, Layer> };
const layers = new Map(Object.entries(architecture.layers));
const problems: string[] = [];

for (const [name, layer] of layers) {
  for (const allowed of layer.mayImport) {
    if (!layers.has(allowed)) {
      problems.push(`architecture.json: layer "${name}" may import unknown layer "${allowed}"`);
    }
  }
}

const dir = mkdtempSync(join(tmpdir(), 'leadline-graph-'));
let graph: Graph;
try {
  const file = join(dir, 'graph.json');
  execFileSync(join(root, 'node_modules', '.bin', 'nx'), ['graph', `--file=${file}`], {
    cwd: root,
    stdio: 'pipe',
    env: { ...process.env, NX_DAEMON: 'false' },
  });
  graph = JSON.parse(readFileSync(file, 'utf8')) as Graph;
} finally {
  rmSync(dir, { recursive: true, force: true });
}

const layerOf = new Map<string, string>();
for (const [project, node] of Object.entries(graph.graph.nodes)) {
  const tags = (node.data.tags ?? []).filter((t) => t.startsWith('layer:')).map((t) => t.slice('layer:'.length));
  const [tag] = tags;
  if (tag === undefined || tags.length > 1) {
    problems.push(`${project}: needs exactly one layer:<name> tag, has [${tags.join(', ')}]`);
    continue;
  }
  const layer = layers.get(tag);
  if (layer === undefined) {
    problems.push(`${project}: tag layer:${tag} names no layer in architecture.json`);
    continue;
  }
  if (!layer.packages.includes(project)) {
    problems.push(`${project}: is tagged layer:${tag} but architecture.json does not list it in that layer`);
  }
  layerOf.set(project, tag);

  const manifest = JSON.parse(readFileSync(join(root, node.data.root, 'package.json'), 'utf8')) as {
    dependencies?: Record<string, string>;
  };
  for (const [dep, version] of Object.entries(manifest.dependencies ?? {})) {
    if (!version.startsWith('workspace:') && !layer.thirdParty) {
      problems.push(`${project}: layer "${tag}" may not depend on third-party package ${dep}; put it behind a port in adapters`);
    }
  }
}

for (const [name, layer] of layers) {
  for (const pkg of layer.packages) {
    if (!(pkg in graph.graph.nodes)) {
      problems.push(`architecture.json: layer "${name}" lists ${pkg}, which is not an Nx project`);
    }
  }
}

for (const [project, deps] of Object.entries(graph.graph.dependencies)) {
  const from = layerOf.get(project);
  if (from === undefined) {
    continue;
  }
  const allowed = layers.get(from)?.mayImport ?? [];
  for (const { target } of deps) {
    const to = layerOf.get(target);
    if (to !== undefined && to !== from && !allowed.includes(to)) {
      problems.push(`${project} (${from}) depends on ${target} (${to}); architecture.json allows only [${allowed.join(', ')}]`);
    }
  }
}

if (problems.length > 0) {
  process.stderr.write(`Architecture check failed:\n${problems.map((p) => `  - ${p}`).join('\n')}\n`);
  process.exit(1);
}
process.stdout.write(`Architecture check passed: ${layerOf.size} projects match architecture.json.\n`);
