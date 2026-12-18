import json, re, sys
from pathlib import Path
from subprocess import run
def check(txt):
    source=Path("Audit.lean").read_text()
    names=re.findall(r'^#print axioms (\S+)',source,re.M)
    required=json.loads(Path("comparator.json").read_text())
    allowed={'propext','Classical.choice','Quot.sound'}
    if required['challenge_module']!='CheckChallenge' or required['solution_module']!='Solution' or required['definition_names']:
        raise ValueError('comparison modules')
    if required['theorem_names']!=['Test5.criterion_iff','Test5.reflection16','Test5.pair45','Test5.sniep5']:
        raise ValueError('compared theorems')
    for key in ['Persistent.sniep5','Persistent.Weighted.degree98','Persistent.Change.degree70',
                'Persistent.Change.degree45','Persistent.fiber_multiplicity','Persistent.criterion_iff']:
        if key not in names: raise ValueError(key)
    statement=Path('Challenge.lean').read_text()
    imports=re.findall(r'^(?:public )?import (.*)',statement,re.M)
    if not imports or not all(s.startswith('Mathlib.') for s in imports):
        raise ValueError('Challenge import closure')
    if set(required["permitted_axioms"])!=allowed or not set(required["theorem_names"])<=set(names):
        raise ValueError('comparison configuration')
    if len(names)!=547 or names!=re.findall(r'^#check (\S+)',source,re.M) or len(set(names))!=len(names):
        raise ValueError('duplicate or missing type checks')
    seen=[]
    for match in re.finditer(r"^'([^\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",txt,re.M):
        name,axioms=match.groups()
        bad={a.strip() for a in (axioms or '').split(',') if a.strip()}-allowed
        if bad: raise ValueError((name,bad))
        seen.append(name)
    if names!=seen or re.search(r'\b(?:warning|error):',txt): raise ValueError(('audit inventory',seen))
    print('PASS',len(names),'audited,',len(required["theorem_names"]),'configured for comparator')
if __name__=='__main__':
    txt=run(['lake','env','lean','Audit.lean'],capture_output=True,text=True,check=True).stdout
    print(txt)
    check(txt)
    for mutant in (txt.replace('propext','sorryAx',1),txt.replace('depends on axioms','missing',1)):
        try:check(mutant)
        except ValueError:pass
        else:raise RuntimeError('accepted damaged report')
    print('rejected unexpected axiom and missing report')
