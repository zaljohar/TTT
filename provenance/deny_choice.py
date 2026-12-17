"""Check that removing classical choice from the allow list makes NanoDa reject the genuine export."""
from pathlib import Path
import hashlib, json, subprocess, tempfile

source = Path('frozen/proof.ndjson').resolve()
checker = Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip()) / 'bin' / 'nanoda_bin'
config = dict(export_file_path=str(source), permitted_axioms=['propext','Quot.sound'],
              nat_extension=True, string_extension=True, unpermitted_axiom_hard_error=True,
              print_success_message=True, pp_to_stdout=True)
with tempfile.TemporaryDirectory() as d:
    fn = Path(d)/'control.json'
    fn.write_text(json.dumps(config))
    res = subprocess.run([checker,fn], capture_output=True, text=True)
info = res.stdout+res.stderr
print('Input SHA-256',hashlib.sha256(source.read_bytes()).hexdigest())
print('Exit code',res.returncode)
print(info)
if res.returncode != 1 or 'unpermitted axiom "Classical.choice"' not in info:
    raise SystemExit('Unexpected NanoDa response')
print('PASS NanoDa detected the forbidden axiom.')
