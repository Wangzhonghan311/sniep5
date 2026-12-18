"""Replay a transcript, then cross-check the answer at the original projection.
For simple fibers use a separate computation in the shifted n coordinate.
"""
import json,sys
from pathlib import Path
import sympy as s
import raw98
from regress import replay

def verify(path):
    if not __debug__: raise RuntimeError("enable assertions")
    data=json.loads(Path(path).read_text())
    replay(data)
    vals=sorted(map(s.Rational,data['values']),reverse=True)
    ok,branch=raw98.decision(vals)
    if ('SAT' if ok else 'UNSAT')!=data['status']:
        raise ValueError('disagreement with degree 98')
    method='replay and raw98'
    if branch=='(19)':
        total=sum(vals)
        r,a,b,c,d=[v/total for v in vals]
        projection=next(t for t in data['trace'] if t['test']=='projection')
        # The separate route is only used when its exact simple-fiber checks apply.
        if all(t['test']!='field' for t in data['trace']):
            from boundary import check
            try:
                reduced=check(r+a,b,-c,-d,[(r,ok)],1)
            except (StopIteration,ArithmeticError,NotImplementedError):
                method+=' (auxiliary lifting inconclusive)'
            else:
                if list(map(s.Rational,projection['monic']))!=reduced.all_coeffs():
                    raise ValueError('different projection')
                method+=', independent n-coordinate lifting'
    print(path, data['status'], method)
if __name__=='__main__':
    if len(sys.argv)<2: raise SystemExit('usage: python check_certificate.py FILE ...')
    for name in sys.argv[1:]: verify(name)
