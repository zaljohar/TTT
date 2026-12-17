"""Test the real proof and/or an intentional corruption with bundled Lean 4.36 checkers."""
import argparse, os, pathlib, subprocess, hashlib, json, tempfile, time, sys
P=pathlib.Path
ap=argparse.ArgumentParser()
ap.add_argument('export',type=P)
ap.add_argument('output',type=P)
ap.add_argument('--names',nargs='+',default=['leanchecker','leanchecker-paranoid','lean4lean','nanoda_bin','con-leche','con-ron'])
ap.add_argument('--break-proof',action='store_true')
a=ap.parse_args()
if sys.flags.optimize:
    raise SystemExit('Assertions must be enabled')
a.output.mkdir(parents=True,exist_ok=True)
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=a.export.resolve()
sha=digest(source)
tools=P(subprocess.check_output(['lean','--print-prefix'],text=True).strip())/'bin'
print('Original SHA-256',sha,flush=True)
def corrupt(fn):
    # Change the final proof only. Use a closed natural number with the wrong type.
    rows=source.read_bytes().splitlines(keepends=True)
    last=json.loads(rows[-1])
    assert 'thm' in last
    target=last['thm']['name']
    assert any(b'"end_to_end"' in line and json.loads(line).get('in')==target for line in rows)
    e=json.loads(next(line for line in rows if b'"natVal":"0"' in line))
    idx=last['thm']['value']
    assert idx!=e['ie']
    last['thm']['value']=e['ie']
    with fn.open('wb') as f:
        f.writelines(rows[:-1]);f.write(json.dumps(last,separators=(',',':')).encode()+b'\n')
    print('Control replaces Direct.end_to_end proof by 0 : Nat',idx,'->',e['ie'],flush=True)
with tempfile.TemporaryDirectory() as td:
    work=P(td)
    path=source
    if a.break_proof:
        path=work/'bad.ndjson'
        corrupt(path)
    expected=digest(path)
    test='negative' if a.break_proof else 'positive'
    print('Run',test,'input', expected,flush=True)
    cfg={'export_file_path':str(path),'permitted_axioms':['propext','Quot.sound','Classical.choice'],
         'nat_extension':True,'string_extension':True,'unpermitted_axiom_hard_error':True,'print_success_message':True,'pp_to_stdout':True}
    (work/'config.json').write_text(json.dumps(cfg))
    args={'leanchecker':['--from-export',str(path)],'leanchecker-paranoid':['--from-export',str(path)],
          'lean4lean':['--import',str(path)],'nanoda_bin':[str(work/'config.json')],
          'con-leche':['--verified','--jobs=3',str(path)],'con-ron':['--verified','--jobs=3',str(path)]}
    signatures={'leanchecker':'accepts the solution','leanchecker-paranoid':'accepts the solution','lean4lean':'checked ', 'nanoda_bin':'with no errors','con-leche':'declarations (--verified)','con-ron':'declarations (--verified)'}
    failures=[]
    for name in a.names:
        tool=tools/name
        before=time.monotonic()
        env=os.environ.copy()
        # For this malformed input alone Lean4Lean uses its fallback printer.
        # Require the full target-specific kernel diagnostic, never just an abort.
        if name=='lean4lean' and a.break_proof:
            env.pop('LEAN_ABORT_ON_PANIC',None)
        r=subprocess.run([str(tool)]+args[name],capture_output=True,text=True,errors='replace',env=env)
        info=r.stdout+r.stderr
        status=f'{name} exit={r.returncode} seconds={time.monotonic()-before:.1f}'
        print(status,info[-280:],flush=True)
        (a.output/f'{name}-{test}.txt').write_text(f'{status}\ntool_sha256 {digest(tool)}\ninput_sha256 {expected}\n{info}')
        assert digest(path)==expected and digest(source)==sha
        if a.break_proof:
            if name=='nanoda_bin':
                expected_failure = r.returncode==101 and 'assertion failed: self.def_eq(u, v)' in info
            else:
                expected_failure = r.returncode==1 and 'type mismatch' in info and 'Direct.end_to_end' in info
            if not expected_failure or signatures[name] in info:
                failures.append(name)
        elif r.returncode or signatures[name] not in info or 'PANIC' in info:
            failures.append(name)
    if failures: raise SystemExit('Unexpected result, inspect '+str(failures))
    print('PASS',test,', '.join(a.names))
