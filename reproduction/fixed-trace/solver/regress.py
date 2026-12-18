"""Exact replay. Run in this directory with Python 3.12 + SymPy 1.14."""
from pathlib import Path
import json, sys
import sympy as s
import criterion as m
from copy import deepcopy

def replay(data):
    if data != m.certificate(data['values']):
        raise ValueError('certificate mismatch')

def check():
    if not __debug__: raise RuntimeError('enable assertions')
    tests=[json.loads(row)[:2] for row in Path('old-results.jsonl').read_text().splitlines()]
    assert len(tests)==11
    for r,expected in [('9544.8665','UNSAT'),('9544.8666','SAT')]:
        tests.append(([r,str(13353-s.Rational(r)),2920,-6816,-7250],expected))
    for i,(xs,expected) in enumerate(tests):
        cert=m.certificate(xs)
        assert cert['status']==expected
        assert m.certificate([s.Rational(v)*s.Rational(7,13) for v in xs[::-1]])['status']==expected
        print(i,xs,expected,cert['branch'],flush=True)
        if i in (2,5,9,10,11,12):
            f=Path('certificates')/f'{i}.json'
            if '--generate' in sys.argv:
                f.parent.mkdir(exist_ok=True)
                f.write_text(json.dumps(cert,indent=1)+'\n')
            assert json.loads(f.read_text())==cert
    for key in ['status','factor','root']:
        mutant=deepcopy(cert)
        if key=='status': mutant['status']='UNSAT'
        if key=='factor': next(d for d in mutant['trace'] if d['test']=='projection')['monic'][-1]='0'
        if key=='root': mutant['trace'][-1]['z']=['0','0']
        try: replay(mutant)
        except ValueError as e:
            assert str(e)=='certificate mismatch'
            print('rejected',key)
        else: raise ArithmeticError(key)
    print('13/13 and scaled permutations OK')
if __name__=='__main__': check()
