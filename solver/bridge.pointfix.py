import sympy as s
from sympy.polys.rings import ring
from sympy.polys.domains import QQ, ZZ
from time import perf_counter
from math import lcm
import json
R,j,u=ring('j,u',QQ); U,v=ring('u',QQ); J,x=ring('j',ZZ)
# Old exact small integer matrix, not rounded eigenvalues.
M=s.Matrix([[5,12,0,0,13],[12,0,15,0,0],[0,15,0,12,0],[0,0,12,3,14],[13,0,0,14,0]])
assert M.charpoly().all_coeffs()==[1,-8,-863,4439,152046,-1120815]
f=s.Poly(M.charpoly().as_expr()); assert f.count_roots(8,s.oo)==3 and f.count_roots(-s.oo,0)==2
# Characteristic polynomial p(x+u) = characteristic polynomial of M-uI.
x0=s.Symbol('x'); u0=s.Symbol('u'); p=M.charpoly(x0).as_expr(); coeff=s.Poly(p.subs(x0,x0+u0),x0).all_coeffs()[1:]
t,e2,e3,e4,e5=[R.from_expr((-1)**i*c.subs(u0,s.Symbol('u'))) for i,c in enumerate(coeff,1)]
d=6*j+t; G=4*d; w=j+t/2
Z=4*t*j*w-2*t**3+8*t*e2-12*e3
pn=t*t*d-Z; Nn=4*j*j*d-Z
Bn=(pn-G*e2-2*G*j*w)/3
Xn=(Bn+G*j*w)**2-Z*G*w*w-pn*Bn+Bn*Bn-e4*G*G
dn=(Bn+Nn)*(Bn*Nn+Xn); Jn=dn+2*Bn*(Xn-Nn*Nn)
H=t*Nn*(e5*G*G-Bn*t*(Bn+Nn))*G-4*Bn*Z*(Xn-Nn*Nn)-dn*(t*j*G+2*Z)
K=pn*Jn*Jn-2*Bn*Xn*t*t*dn*G
assert H.degree(j)==11 and K.degree(j)==20
assert max(a+b for a,b in H)==12 and max(a+b for a,b in K)==21
# Constant scaling only. Standard subresultants of these integer polynomials.
def integerize(f):
    c=lcm(*(int(q.denominator) for q in f.values())); return f*c,c
H,hscale=integerize(H); K,kscale=integerize(K)
guards=[j,Z,pn,Nn,Bn-Nn,Xn,t*t*dn*G-2*pn*Jn]
def jp(f):
    return [U.from_dict({(b,):c for (a,b),c in f.items() if a==i}) for i in range(f.degree(j)+1)]
hc,kc=jp(H),jp(K); gc=list(map(jp,guards))
tt=jp(t)[0]; delta=jp(-20*t**3/9+8*t*e2-12*e3)[0]; fac=tt**20*delta**29
# Newton interpolation, arbitrary distinct integer nodes. (coefficient arrays low-first)
def interp(nodes,vals):
    out=U.zero; basis=U.one
    for a,b in zip(nodes,vals):
        out+=basis*((b-out.evaluate(v,a))/basis.evaluate(v,a));basis*=v-a
    return out

def scalar(f,a):return J.from_dict({(i,):ZZ(p.evaluate(v,a)) for i,p in enumerate(f) if p.evaluate(v,a)})
def evaluate(a):
    hh,kk=scalar(hc,a),scalar(kc,a)
    # Higher-degree polynomial first: swapped R has even 11*20 sign.
    seq=kk.subresultants(hh)
    deg=[f.degree() for f in seq]
    # All regular degrees -> final linear term is exactly S_1, no defective scaling.
    if deg!=[20]+list(range(11,-1,-1)):return None
    r=QQ(seq[-1].get((0,)))
    return (r/fac.evaluate(v,a), QQ(seq[-2].get((0,),0)), QQ(seq[-2].get((1,),0)))
start=perf_counter(); nodes=[]; vals=[]
for a in range(0,1000):
    if not fac.evaluate(v,a):continue
    got=evaluate(a)
    if got is None:continue
    nodes.append(a); vals.append(got)
    if len(nodes)==223:break
assert len(nodes)==223
S=interp(nodes[:145],[z[0] for z in vals[:145]])
C=interp(nodes[:221],[z[1] for z in vals[:221]])
D=interp(nodes[:220],[z[2] for z in vals[:220]])
assert (S.degree(),C.degree(),D.degree())==(144,220,219)
for a,z in zip(nodes[221:],vals[221:]):assert tuple(q.evaluate(v,a) for q in [S,C,D])==z
# Independent unstripped resultant interpolation (no use of the factor theorem).
raw_nodes=list(range(252))
raw=interp(raw_nodes,[QQ(scalar(hc,a).resultant(scalar(kc,a))) for a in raw_nodes])
assert raw.degree()==251 and raw==S*fac
# Independent determinant definition of S_1: 29 rows, columns j^29...j^2, j^i.
# Rows for K (degree 20) shifted 9..0, then H shifted 18..0.
for a in [nodes[0],nodes[-1]]:
    hh,kk=scalar(hc,a),scalar(kc,a)
    rows=[kk*x**i for i in range(9,-1,-1)]+[hh*x**i for i in range(18,-1,-1)]
    for i,f in [(0,C),(1,D)]:
        det=s.Matrix([[int(r.get((k,),0)) for k in list(range(29,1,-1))+[i]] for r in rows]).det(method='domain-ge')
        assert QQ.convert(det)==f.evaluate(v,a)
print('PASS independent raw R and four S1 determinants',flush=True)
# The mathematical degree bounds make these interpolation identities exact.
print('projection and S1 interpolation',perf_counter()-start,'s',flush=True)
print('degree',S.degree(),C.degree(),D.degree(), 'scales',hscale,kscale,flush=True)
# Isolate roots of the squarefree residual. For nonzero D, j=-C/D.
sp=s.Poly(S.as_expr(),u0,domain=s.QQ).sqf_part(); sp=sp.clear_denoms()[1].primitive()[1]
print('squarefree degree',sp.degree(),flush=True)
start=perf_counter(); roots=sp.intervals(inf=0,sup=s.Rational(8,5),eps=s.Rational(1,10**6));print('roots',roots,'seconds',perf_counter()-start,flush=True)
# Rational interval arithmetic via scaled integers, outward rounding.
BITS=4096; B=1<<BITS
def box(q):
    q=QQ.convert(q); n=int(q.numerator)*B; d=int(q.denominator);return n//d,-((-n)//d)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):
    z=[i*j for i in a for j in b]; return min(z)//B,-((-max(z))//B)
def div(a,b):
    if b[0]<=0<=b[1]:return None
    z=[s.Rational(i*B,j) for i in a for j in b]; return int(s.floor(min(z))),int(s.ceiling(max(z)))
def sign(a):return 1 if a[0]>0 else -1 if a[1]<0 else 0 if a==(0,0) else None
def arr(f):return [box(f.get((i,),0)) for i in range(f.degree()+1)]
ca,da=arr(-C),arr(D); ga=[[arr(q) if q else [(0,0)] for q in g] for g in gc]
def hor(a,z):
    out=(0,0)
    for c in reversed(a):out=add(mul(out,z),c)
    return out
def check(lo,hi):
    z=(box(lo)[0],box(hi)[1]); jj=div(hor(ca,z),hor(da,z))
    if jj is None:return None,None,None
    signs=[]
    for g in ga:
        y=(0,0)
        for q in reversed(g):y=add(mul(y,jj),hor(q,z))
        signs.append(sign(y))
        if signs[-1] in [-1,0]:return 'REJECT_GUARD',jj,signs
    return ('SAT' if all(x==1 for x in signs) else None),jj,signs

def check_point(q):
    """Exact rational-root check; no fixed-precision sign decisions."""
    q=QQ.convert(q)
    dd=D.evaluate(v,q)
    if not dd:return 'UNRESOLVED_FIBER',None,None
    j0=-C.evaluate(v,q)/dd
    def ev(coeffs):
        out=QQ.zero
        for a in reversed(coeffs):out=out*j0+a.evaluate(v,q)
        return out
    if ev(hc) or ev(kc):return 'UNRESOLVED_FIBER',None,None
    signs=[(val>0)-(val<0) for val in map(ev,gc)]
    return ('SAT' if all(x==1 for x in signs) else 'REJECT_GUARD'),box(j0),signs

# Exact bisection of the squarefree integer projection with homogeneous Horner.
pco=list(map(int,sp.all_coeffs())); n=len(pco)-1
def esign(q):
    a,b=map(int,(q.p,q.q)); z=pco[0]; power=b
    for c in pco[1:]:z=z*a+c*power;power*=b
    return (z>0)-(z<0)
records=[]
for (lo,hi),m in roots:
    if lo==hi and lo==s.Rational(8,5):continue
    sl=esign(lo); assert lo==hi or sl*esign(hi)<0
    status,jj,signs=None,None,None
    for i in range(1025):
        if i%16==0:
            status,jj,signs=check(lo,hi)
            if status:break
        if lo==hi:break
        mid=(lo+hi)/2; sm=esign(mid)
        if sm==0:lo=hi=mid
        elif sm==sl:lo=mid
        else:hi=mid
    if lo==hi:
        status,jj,signs=check_point(lo)
    elif status is None:
        status,jj,signs=check(lo,hi)
    if status is None:status='UNRESOLVED_FIBER'
    if status=='SAT':
        # Additional 64 exact bisections for a tighter matrix display.
        for _ in range(64):
            if lo==hi:break
            mid=(lo+hi)/2; sm=esign(mid)
            if sm==0:lo=hi=mid
            elif sm==sl:lo=mid
            else:hi=mid
        status,jj,signs=check_point(lo) if lo==hi else check(lo,hi)
        assert status=='SAT'
    rec=dict(status=status or 'UNKNOWN',steps=i,interval=[str(lo),str(hi)],signs=signs,j_interval_binary=[str(a) for a in jj] if jj else None,bits=BITS)
    print('fiber',rec['status'],i,'u',float(lo),'j',float(s.Rational(jj[0],B)) if jj else None,signs,flush=True)
    records.append(rec)
    if status=='SAT':break
assert any(r['status']=='SAT' for r in records),records
# Display only: evaluate defining algebraic matrix on narrow rational interval midpoints.
r=next(r for r in records if r['status']=='SAT')
u_mid=sum(map(s.Rational,r['interval']))/2
j_mid=sum(map(int,r['j_interval_binary']))/s.Integer(2*B)
q=lambda f:s.N(f.as_expr().subs({u0:u_mid,s.Symbol('j'):j_mid}),40)
T=q(t); z=q(Z)/q(d); ab=q(pn)/q(G); N=q(Nn)/q(G); BB=q(Bn)/q(G); X=q(Xn)/q(G)**2
c=T/2-ab*(BB*N*(BB-N)+X*(3*BB+N))/(T*(BB+N)*(BB*N+X))
h=s.sqrt(z); k=c-h/2; L=j_mid+h/2; a=(T+h)/2; b=(T-h)/2
A=b*(k+L)*(L-h)/k; Cedge=a*(k+L)*L/(k+h); E=BB-N*(b-k)/k; De=BB-N*(b-k)/(k+h)
# M diag(a,0,0,b,0), edge order A,B,C,D,E. Check by numeric eigenspectrum.
import numpy as np
Mm=np.diag([float(a+u_mid),float(u_mid),float(u_mid),float(b+u_mid),float(u_mid)])
for i,vv in enumerate([A,BB,Cedge,De,E]):Mm[i,(i+1)%5]=Mm[(i+1)%5,i]=float(s.sqrt(vv))
print('approx matrix (not certificate):',Mm.tolist(),flush=True)
err=max(abs(np.linalg.eigvalsh(Mm)-np.linalg.eigvalsh(np.array(M).astype(float))))
print('approx eigenvalue max error',err,flush=True);assert err<1e-10
out={'matrix':M.tolist(),'charpoly':list(map(int,M.charpoly().all_coeffs())),'nodes':nodes,'scale':[hscale,kscale],'S':list(map(str,[S.get((i,),0) for i in range(145)])),'C':list(map(str,[C.get((i,),0) for i in range(221)])),'D':list(map(str,[D.get((i,),0) for i in range(220)])),'records':records}
out['matrix']=[[int(x) for x in row] for row in out['matrix']]
with open('certificate.json','w') as f:json.dump(out,f)
print('PASS actual old nonreflection counterexample: core SAT',flush=True)
