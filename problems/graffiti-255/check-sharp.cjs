// Run from any directory with: node check-sharp.cjs
// Requires the Lean release pinned in lean-toolchain, with no external Lean packages.
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { spawnSync } = require('node:child_process');

const env = { ...process.env };
const windows = process.platform === 'win32';
const localBin = path.join(os.tmpdir(), 'math-paper-native-audit-4.33.1', 'lean-4.33.1-windows', 'bin');
const cached = windows && fs.existsSync(path.join(localBin, 'lean.exe'));
const bin = env.LEAN_BIN || (cached ? localBin : undefined);
const lake = bin ? path.join(bin, windows ? 'lake.exe' : 'lake') : 'lake';
if (bin) {
  const key = Object.keys(env).find(name => name.toUpperCase() === 'PATH') || 'PATH';
  env[key] = bin + path.delimiter + (env[key] || '');
}

function run(args) {
  process.stdout.write('lake ' + args.join(' ') + '\n');
  const result = spawnSync(lake, args, { cwd: __dirname, env, encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 });
  if (result.error) throw result.error;
  const log = (result.stdout || '') + (result.stderr || '');
  process.stdout.write(log);
  if (result.status !== 0) throw new Error('Lake exited with ' + (result.status ?? result.signal));
  return log;
}

try {
  const version = run(['env', 'lean', '--version']);
  if (!version.includes('version 4.33.1,')) throw new Error('The pinned Lean 4.33.1 release is required.');
  run(['build']);
  const report = run(['env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true', 'Audit.lean']);
  const allowed = new Set(['propext', 'Classical.choice', 'Quot.sound']);
  const axioms = [...report.matchAll(/depends on axioms:\s*\[([^\]]*)\]/g)];
  if (!axioms.length) throw new Error('No axiom audit was reported.');
  for (const match of axioms) {
    for (const name of match[1].split(',').map(item => item.trim()).filter(Boolean)) {
      if (!allowed.has(name)) throw new Error('Unexpected proof dependency: ' + name);
    }
  }
  run(['env', 'leanchecker', '--fresh', '--verbose', 'SharpConstant']);
  process.stdout.write('Build, axiom audit and fresh kernel replay passed.\n');
} catch (error) {
  process.stderr.write(String(error.message) + '\n');
  process.exitCode = 1;
}
