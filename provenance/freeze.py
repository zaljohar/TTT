"""Freeze the unmodified issued statements, replacing only their proof bodies in the challenge."""
import re,hashlib,zipfile,sys
from pathlib import Path
root=Path(__file__).resolve().parent
archive=root.parent/'frozen/TTT-Direct-Omega-Lean.zip'
assert hashlib.sha256(archive.read_bytes()).hexdigest()=='4ab8b4c7aedc0afe2a6e5e73b88738a1c341105f64b7b2e0bb73922398370c49'
work=Path(sys.argv[1]).resolve()
spec=work/'spec'
orig=work/'solution'
assert not spec.exists() and not orig.exists() and not sys.flags.optimize

targets=(root.parent/'checks/targets.txt').read_text().splitlines()
hits=[]
lines=[]
with zipfile.ZipFile(archive) as z:
 for file in z.namelist():
    path=Path(*Path(file).parts[1:])
    if not (str(path).startswith('Direct') or str(path) in {'lakefile.toml','lake-manifest.json','lean-toolchain'}): continue
    data=z.read(file).decode()
    assert not path.is_absolute() and '..' not in path.parts
    (orig/path).parent.mkdir(exist_ok=True,parents=True)
    (orig/path).write_text(data)
    out=spec/path
    out.parent.mkdir(exist_ok=True,parents=True)
    for name in targets:
        if name=="Direct.Windows.ttt" and path.name!="Semantics.lean": continue
        short=name.rsplit('.',1)[1]
        regex=r'(?m)^theorem ((?:[A-Za-z_]+\.)?'+re.escape(short)+r')(?=\s|\b)'
        found=list(re.finditer(regex,data))
        if len(found)==0: continue
        assert len(found)==1,(path,name)
        m=found[0]
        if not name.endswith('.'+m[1]): continue
        a=m.start()
        k=re.search('(?m)^\\S',data[m.end():])
        j=m.end()+k.start() if k else len(data)
        code=data[a:j]
        b=re.search(r' :=(?=\s)| where(?=\s)',code)
        assert b,(name,code)
        header=code[:b.start()]
        data=data[:a]+header+' := by sorry\n\n'+data[j:]
        hits.append(name)
        lines.append(f'{name} | {path}\n{header}\n')
    out.write_text(data)
assert sorted(hits)==sorted(targets),hits
assert (root.parent/'frozen/frozen-statements.txt').read_text()==('\n'.join(lines))
print('Frozen baseline from archived v1.0.0.', len(hits),'target statements')
