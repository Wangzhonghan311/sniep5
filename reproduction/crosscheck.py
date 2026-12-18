"""Run the two solver interfaces on the same exact rational spectra."""
import json, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parent
FIXED = ROOT / 'fixed-trace' / 'solver'
sys.path[:0] = [str(ROOT / 'common-shift' / 'solver'), str(FIXED)]
import sniep5, criterion, sympy
if not __debug__ or sympy.__version__ != '1.14.0':
    raise RuntimeError('Enable assertions and use SymPy 1.14.0')

def run():
    rows = [json.loads(line) for line in (FIXED/'old-results.jsonl').read_text().splitlines()]
    if len(rows) != 11:
        raise ValueError('Unexpected size of the regression set')
    if sys.argv[1:] not in ([], ["--extended"]):
        raise SystemExit("usage: crosscheck.py [--extended]")
    if sys.argv[1:]:
        rows.extend([
            [['9544.8665', '3808.1335', 2920, -6816, -7250], 'UNSAT', None, None],
            [['9544.8666', '3808.1334', 2920, -6816, -7250], 'SAT', None, None],
            [[5, 2, 1, -1, -2], 'SAT', 'exterior', None],
        ])
    for i, (xs, expected, old_branch, _) in enumerate(rows):
        a = sniep5.solve(xs)
        b = criterion.certificate(xs)
        if not (a['status'] == b['status'] == expected in ('SAT', 'UNSAT')):
            raise ValueError((i, xs, a['status'], b['status'], expected))
        if old_branch and old_branch != a['branch']:
            raise ValueError((i, a['branch'], old_branch))
        print(json.dumps([i, xs, a['status'], a['branch'], b['status'], b['branch']]), flush=True)
    print(f'{len(rows)} paired decisions agree')
if __name__ == '__main__':
    run()
