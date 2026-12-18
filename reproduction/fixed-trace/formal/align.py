"""Check the nine mathematical definitions, including all guards, as source text."""
from pathlib import Path
import re
def definitions(text):
    segment=text.split('abbrev Spec :=',1)[1].split('\nend\n',1)[0]
    return ' '.join(re.sub(r'/--.*?-/', '',segment, flags=re.S).split())
gold=definitions(Path('Challenge.lean').read_text())
for rel in ('Solution.lean','Persistent/Defs.lean'):
    body=definitions(Path(rel).read_text())
    if gold!=body:raise ValueError(rel)
if gold.count(' def ')+gold.count(' abbrev ')!=8:raise ValueError('inventory')
for old,new in [('Y<D*Z','Y≤D*Z'),('≤ 45','≤ 44'),('0<4*n','0≤4*n')]:
    if gold.replace(old,new)==gold:raise ValueError(old)
print('9 definitions aligned across specification, solution and implementation')
