import sys, json
sys.path.insert(0,'old')
import sniep5, raw98
tests=[(3,3,-2,-2,-2),(1,0,0,0,-1),(1000,350,350,-714,-714),(140,49,49,-100,-100),(100,35,34,-72,-72),(1000,363,350,-680,-747),(1000,350,350,-715,-715),(200,100,99,-154,-155),(100,36,36,-72,-72),(9544,3809,2920,-6816,-7250),(9545,3808,2920,-6816,-7250)]
from pathlib import Path
expected=[json.loads(row) for row in Path('../solver/old-results.jsonl').read_text().splitlines()]
assert len(expected)==len(tests)
for idx,x in enumerate(tests):
 a=sniep5.solve(x)
 b,l=raw98.decision(x)
 assert a['status']==('SAT' if b else 'UNSAT')
 assert [list(x),a["status"],a["branch"],l]==expected[idx]
 print(json.dumps([x,a['status'],a['branch'],l]),flush=True)
print('11 frozen rows reproduced')
