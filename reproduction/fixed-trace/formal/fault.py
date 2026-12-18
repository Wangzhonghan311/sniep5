"""Negative tests outside the source tree. Run from the Lean package root."""
import subprocess, tempfile
from pathlib import Path

def reject(command, mark, cwd):
    p = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True)
    if not p.returncode or mark not in p.stdout:
        raise RuntimeError(p.stdout[:1800])
    print('REJECTED', mark)

with tempfile.TemporaryDirectory(dir=Path.cwd().parent) as d:
    d=Path(d)
    for token, marker in [('axiom','custom axiom'), ('sorry','forbidden'),
                          ('native_decide','forbidden')]:
        (d/'Challenge.lean').write_text('module\n'+token+'\n')
        reject(['python3','-B',str(Path.cwd()/'scan.py')],marker,d)
    challenge=Path('CheckChallenge.lean').read_text()
    for label,src in [('45 -> 44',challenge.replace('≤ 45','≤ 44')),
                      ('16 -> 15',challenge.replace('≤ 16','≤ 15'))]:
        path=d/'Test.lean'
        path.write_text(src)
        assert challenge!=src
        reject(['lake','env','lean',str(path)],'Type mismatch',Path.cwd())
        print(label)
