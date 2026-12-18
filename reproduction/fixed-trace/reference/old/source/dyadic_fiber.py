"""Outward-rounded dyadic linear-subresultant certificate; unresolved -> UNKNOWN."""
from fractions import Fraction as F
from math import lcm
from time import perf_counter
import json,functools
from itertools import combinations
from sympy.polys.rings import ring
from sympy import QQ
import weak_fixed_shift as cc

def to_frac(v):
    if isinstance(v,F):return v
    if isinstance(v,int):return F(v)
    if hasattr(v,'numerator') and hasattr(v,'denominator'):
        num,den=v.numerator,v.denominator
        return F(int(num() if callable(num) else num),int(den() if callable(den) else den))
    if hasattr(v,'p') and hasattr(v,'q'):return F(int(v.p),int(v.q))
    return F(v)
def coeff(p):return [to_frac(p.get((i,),0)) for i in range(p.degree(),-1,-1)] if p else [F(0)]
def integer_coeff(p):
    c=coeff(p);d=lcm(*(a.denominator for a in c));return [a.numerator*(d//a.denominator) for a in c]
def sign(v):return (v>0)-(v<0)
def exactsign(c,n,d):
    v=c[0];q=1
    for a in c[1:]:q*=d;v=v*n+a*q
    return sign(v)
def scale(gs):
    k=max([0]+[abs(a.numerator).bit_length()-a.denominator.bit_length() for g in gs for a in g if a]);return [[a/(1<<k) for a in g] for g in gs]
class Dyadic:
    def __init__(self,p):self.S=1<<p
    def point(self,a):
        a=to_frac(a);n=a.numerator*self.S;d=a.denominator;return n//d,-((-n)//d)
    def add(self,a,b):return a[0]+b[0],a[1]+b[1]
    def mul(self,a,b):
        v=[x*y for x in a for y in b];return min(v)//self.S,-((-max(v))//self.S)
    def div(self,a,b):
        if b[0]<=0<=b[1]:return None
        v=[F(x*self.S,y) for x in a for y in b];lo=min(v);hi=max(v);return lo.numerator//lo.denominator,-((-hi.numerator)//hi.denominator)
    def eval(self,c,x):
        v=(0,0)
        for a in c:v=self.add(self.mul(v,x),self.point(a))
        return v
    def bracket(self,c,lo,hi):
        lo,hi=to_frac(lo),to_frac(hi);S=self.S
        if lo==hi:return self.point(lo),0
        sl=exactsign(c,lo.numerator,lo.denominator);sh=exactsign(c,hi.numerator,hi.denominator)
        if sl==0:return self.point(lo),0
        if sh==0:return self.point(hi),0
        assert sl*sh==-1
        a=self.point(lo)[0];b=self.point(hi)[1];steps=0
        while b-a>1:
            m=(a+b)//2;sm=exactsign(c,m,S);steps+=1
            if sm==0:return (m,m),steps
            if sm==sl:a=m
            else:b=m
        return (a,b),steps

def homogeneous_zero(f,N,D,g):
    # D != 0 in QQ[u]/(f). Homogenized Horner tests exact equality
    # without constructing the inverse of D in a high-degree number field.
    v=g[0]%f;power=D%f
    for a in g[1:]:
        v=(v*N+a*power)%f
        power=(power*D)%f
    return not v

def linear_check(f,lo,hi,N,D,gs,precisions=(64,128,256,512,1024,2048)):
    # f irreducible, isolated real root; D nonzero mod f; N/D exact common root.
    if not D:return {'status':'UNKNOWN_DEGREE_JUMP'}
    ni,di=scale([coeff(N),coeff(D)]);gg=[(scale([coeff(p) for p in g]),op) for g,op in gs];fi=integer_coeff(f);steps=0;last=None
    for P in precisions:
        A=Dyadic(P);x,n=A.bracket(fi,lo,hi);steps+=n
        jj=A.div(A.eval(ni,x),A.eval(di,x))
        if jj is None:continue
        signs=[]
        for g,op in gg:
            v=(0,0)
            for p in g:v=A.add(A.mul(v,jj),A.eval(p,x))
            sv=1 if v[0]>0 else -1 if v[1]<0 else 0 if v==(0,0) else None;signs.append(sv)
            if sv==-1 or (sv==0 and op=='>'):return dict(status='UNSAT_GUARD',precision=P,steps=steps,signs=signs)
        last=(signs,x,jj)
        if all(sv==1 or (sv==0 and op=='>=') for sv,(_,op) in zip(signs,gg)):
            return dict(status='SAT',precision=P,steps=steps,signs=signs,u_dyadic=list(map(str,x)),j_dyadic=list(map(str,jj)))
    # If all nonzero signs separate but some equalities persist, certify zeros by
    # modular homogeneous Horner. Leave remaining uncertain nonzero signs UNKNOWN.
    if last is not None:
        signs,x,jj=last;zeros=[]
        for i,(g,op) in enumerate(gs):
            if signs[i] is None and homogeneous_zero(f,N,D,g):
                signs[i]=0;zeros.append(i)
                if op=='>':return dict(status='UNSAT_GUARD',precision=P,steps=steps,signs=signs,exact_zero_guards=zeros)
        if all(sv==1 or (sv==0 and op=='>=') for sv,(_,op) in zip(signs,gs)):
            return dict(status='SAT',precision=P,steps=steps,signs=signs,exact_zero_guards=zeros,u_dyadic=list(map(str,x)),j_dyadic=list(map(str,jj)))
    return dict(status='UNKNOWN_INTERVAL_SIGN',precision=P,steps=steps)

def run(path='shift_projection.json'):
    out=json.load(open(path));R,j,u=ring('j,u',QQ);U,uu=ring('u',QQ)
    ls=list(map(QQ,out['spectrum']));co=[sum(functools.reduce(lambda a,b:a*b,p) for p in combinations([a-u for a in ls],i)) for i in range(1,6)]
    old=cc.j;cc.j=j
    try:H,K,guards,_=cc.polynomials(*co)
    finally:cc.j=old
    start=perf_counter();seq=H.subresultants(K);print('subresultant degrees', [p.degree(j) for p in seq], 'seconds',perf_counter()-start,flush=True)
    lin=next(p for p in seq if p.degree(j)==1)
    def jc(p,i):return U.from_dict({(b,):v for (a,b),v in p.items() if a==i})
    records=[]
    for a in out['factors']:
        f=U.from_dict({(len(a['coeffs'])-1-i,):QQ(c) for i,c in enumerate(a['coeffs']) if QQ(c)})
        for lo,hi,_ in a['isolated_intervals']:
            if QQ(lo)==QQ(hi)==sum(ls)/5:continue
            start=perf_counter();D=jc(lin,1)%f;N=(-jc(lin,0))%f
            gs=[([jc(g,i)%f for i in range(g.degree(j),-1,-1)],op) for g,op in guards]
            r=linear_check(f,lo,hi,N,D,gs);r.update(degree=f.degree(),seconds=perf_counter()-start,original_interval=[lo,hi]);print(r,flush=True);records.append(r)
    open('dyadic_results.json','w').write(json.dumps(records,indent=2))
    assert any(r['status']=='SAT' and r['degree']==108 for r in records)
if __name__=='__main__':run()
