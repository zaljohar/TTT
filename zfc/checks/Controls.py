"""Run the archived corruption test with specific rejection and integrity requirements."""
from pathlib import Path
import hashlib
import os
import subprocess
import sys

if sys.flags.optimize:
    raise SystemExit('Run with Python assertions enabled')
proof = Path(sys.argv[1]).resolve()
where = Path(sys.argv[2]).resolve()
expected_bad = '4ef223d7c5f7c228b0acad0985e35b48fac4010324a2ee852f89ec84e151dc0f'
tools = {name: sha for sha, name in (s.split() for s in Path('TOOLS.sha256').read_text().splitlines())}
assert len(tools) == 6
assert hashlib.sha256(proof.read_bytes()).hexdigest() == '1f0271c5482ff083a9d660dfd12372bd92534bf616232d03085fa3d757c8c19f'
# Preserve abort-on-panic except for the known pretty-printer diagnostic on
# the intentionally ill-typed input. A crash alone never passes this test.
for name in tools:
    env = dict(os.environ, LEAN_ABORT_ON_PANIC='1')
    if name == 'lean4lean':
        env.pop('LEAN_ABORT_ON_PANIC')
    subprocess.run([sys.executable, 'checks/Replay.py', proof, where, '--break-proof', '--names', name],
                   env=env, check=True)
    report = (where / f'{name}-negative.txt').read_text()
    assert f'input_sha256 {expected_bad}\n' in report, name
    assert f'tool_sha256 {tools[name]}\n' in report, name
    if name == 'nanoda_bin':
        assert report.startswith('nanoda_bin exit=101 ') and 'assertion failed: self.def_eq(u, v)' in report, name
    else:
        assert report.startswith(f'{name} exit=1 '), name
        assert 'type mismatch' in report.lower() and 'ZF.zfc_proves_con_nf' in report, name
    if name != 'lean4lean':
        assert 'PANIC' not in report, name
    print('PASS verified rejection diagnostic for', name, flush=True)
print('PASS all six rejected the same damaged term in ZF.zfc_proves_con_nf')
