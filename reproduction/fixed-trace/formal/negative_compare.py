"""Run the configured comparator on individually provable but mismatched claims."""
import json, shutil, subprocess, tempfile
from pathlib import Path
root=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(dir=root.parent) as dest:
    d=Path(dest)
    for f in ('lean-toolchain','compare.sh'):
        shutil.copyfile(root/f,d/f)
    (d/'lakefile.toml').write_text('name = "mutation"\n[[lean_lib]]\nname="CheckChallenge"\n[[lean_lib]]\nname="Solution"\n')
    config=json.loads((root/'comparator.json').read_text())
    config['theorem_names']=['Test5.pair45']
    (d/'comparator.json').write_text(json.dumps(config))
    for mod,n in [('CheckChallenge',45),('Solution',46)]:
        (d/(mod+'.lean')).write_text(f'module\npublic theorem Test5.pair45 : (45 : Nat) ≤ {n} := by decide\n')
    subprocess.run(["lake","build"],cwd=d,check=True,capture_output=True)
    p=subprocess.run(['bash','compare.sh'],cwd=d,capture_output=True,text=True)
    print(p.stdout)
    if p.stderr: print(p.stderr)
    report=json.loads(p.stdout)
    comp=report['report']
    if report['judgement']=='accepted' or comp['compare_statements']['judgement']=='success':
        raise RuntimeError('mismatched theorem escaped comparator')
    for k in ['build_solution','build_challenge','export_solution','export_challenge']:
        if comp[k]['judgement']!='success': raise RuntimeError(k)
    print('mismatch rejected after successful builds and exports')
