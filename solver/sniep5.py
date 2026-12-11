"""Unified rational-spectrum dispatcher for Theorem 1.1.
All decisions use exact rational/real algebraic arithmetic. C is core_solver.py.
SAT_Z invokes the known zero-trace theorem; it has no matrix generator here.
The global decision combines the necessary conditions and all applicable branches.
"""
import json,subprocess,sys,time
from pathlib import Path
from itertools import product
import sympy as s
from core_solver import solve as solve_core, spectrum_poly
HERE=Path(__file__).resolve().parent
r=s.Symbol('r')
Q=s.Rational

def pol(v):return s.Poly(v,r,domain=s.QQ)

def exact_sign(v):return int(s.sign(v))

def root_cells(ps,upper):
    # Distinct irreducible factors are coprime. Keep root points, incl. endpoints.
    fac={}
    for p in ps+[pol(r),pol(r-upper)]:
        if p.is_zero or p.degree()<=0:continue
        for f,_ in p.factor_list()[1]:fac[f.monic().as_expr()]=f
    roots=[]
    for f in fac.values():
        for iv,_ in f.intervals(inf=0,sup=upper,eps=Q(1,10**8)):
            roots.append([f,iv])
    while True:
        roots.sort(key=lambda x:x[1][0]);changed=False
        for i in range(len(roots)-1):
            if roots[i][1][1]>=roots[i+1][1][0]:
                for k in (i,i+1):
                    f,(lo,hi)=roots[k]
                    if lo!=hi:roots[k][1]=f.refine_root(lo,hi,steps=8,check_sqf=False)
                changed=True
        if not changed:break
    cells=[]
    for i,(f,iv) in enumerate(roots):
        cells.append((f,iv))
        if i+1<len(roots):
            v=(iv[1]+roots[i+1][1][0])/2
            cells.append((None,(v,v)))
    assert len(cells)<=43
    return cells

def sign_cell(f,iv,p):
    lo,hi=iv
    if lo==hi:return exact_sign(p.eval(lo))
    q=p.rem(f)
    if q.is_zero:return 0
    while True:
        a=b=s.S.Zero
        for c in q.all_coeffs():
            v=[a*lo,a*hi,b*lo,b*hi];a=min(v)+c;b=max(v)+c
        if a>0:return 1
        if b<0:return -1
        lo,hi=f.refine_root(lo,hi,steps=8,check_sqf=False)

def reflect_branch(rho,mu,beta,q,k,tau):
    d=q-mu;assert d>0
    A=2*(r+d)
    Y=k*(rho+beta)-rho*beta-mu*q+tau*d+2*(tau-d)*r-4*r*r
    B=Y+A*(tau-4*r-d)
    C=-(2*r+d)*Y-(tau-2*r)*mu*q+rho*beta*k
    U=A*r*r+B*r+C;Delta=B*B-4*A*C
    ps=list(map(pol,[Y,Y+A*r,B,B+2*A*r,B-2*Y,C,U,Delta]))
    cells=root_cells(ps,tau/2)
    for f,iv in cells:
        sy,syu,sb,sbu,sbl,sc,su,sd=[sign_cell(f,iv,p) for p in ps]
        if syu<0:continue
        if sy>=0:ok=(sc>=0 or su>=0) and (sc<=0 or su<=0 or (sb<=0 and sbu>=0 and sd>=0))
        else:ok=su<=0 or (sbl<=0 and sbu>=0 and sd>=0)
        if not ok:continue
        # For F(L)>0 choose the smaller root; if F(L)<0 choose larger.
        # If Y>=0 and C=0, e=0. When Y<0, F(L)>0 by low-trace assumptions.
        branch='zero' if sy>=0 and sc==0 else 'plus' if sy>=0 and sc<0 else 'minus'
        out={'status':'SAT','cells':len(cells),'allocation':list(map(str,[rho,mu,beta,q,k,tau])),'r_interval':list(map(str,iv)),
             'r_polynomial_desc':None if f is None else list(map(str,f.all_coeffs())), 'e_root':branch,'signs':[sy,syu,sb,sbu,sbl,sc,su,sd]}
        # Exact radical matrix for a rational r; for an algebraic r the
        # isolated root, allocation and root choice define the same witness.
        if iv[0]==iv[1]:
            rr=iv[0];aa,bb,cc,yy,dd=[v.subs(r,rr) for v in (A,B,C,Y,Delta)]
            e=s.S.Zero if branch=='zero' else (-bb+(1 if branch=='plus' else -1)*s.sqrt(dd))/(2*aa)
            assert e>=0 and e<=rr and yy+aa*e>=0
            g=rr-e;h=tau-2*rr;z=rr+d;xx=s.sqrt((mu-e)*(q+e));y=s.sqrt((yy+aa*e)/2)
            out['matrix_radicals']=[[str(v) for v in row] for row in [[g,xx,0,0,z],[xx,e,y,0,0],[0,y,h,y,0],[0,0,y,e,xx],[z,0,0,xx,g]]]
            # Exact block polynomial verification, no eigensolver tolerance.
            x=s.Symbol('x');O=s.Matrix([[g-z,xx],[xx,e]]);E=s.Matrix([[g+z,xx,0],[xx,e,s.sqrt(2)*y],[0,s.sqrt(2)*y,h]])
            assert s.simplify(O.charpoly(x).as_expr()-(x-mu)*(x+q))==0
            assert s.simplify(E.charpoly(x).as_expr()-(x-rho)*(x-beta)*(x+k))==0
        return out
    return {'status':'UNSAT_BRANCH','cells':len(cells)}

def reflection(l):
    rho,a,b,ns,nl=l;tau=sum(l);records=[]
    for (mu,beta),(q,k) in product([(a,b),(b,a)],[(-ns,-nl),(-nl,-ns)]):
        rec=reflect_branch(rho,mu,beta,q,k,tau);records.append(rec)
        if rec['status']=='SAT':return {'status':'SAT','records':records}
    return {'status':'UNSAT_R','records':records}

def zero_trace(l):return max(l)>=0 and l[0]>=-l[-1] and sum(l)==0 and l[1]+l[-1]<=0 and sum(v**3 for v in l)>=0

def solve(l,fast=True):
    l=sorted(map(Q,l),reverse=True)
    if len(l)!=5:raise ValueError('five rational eigenvalues required')
    p,q,r0,s0,t=l;tau=sum(l)
    out={'spectrum':list(map(str,l)),'scope':'SNIEP5 Theorem 1.1, rational eigenvalues'}
    if not (p>=0 and p>=-t and tau>=0 and p+r0+s0>=0):return dict(out,status='UNSAT',branch='necessary_conditions')
    if tau==0:return dict(out,status='SAT' if zero_trace(l) else 'UNSAT',branch='zero_trace',matrix_generator='not implemented; classical zero-trace theorem')
    if r0<=tau:
        command='const m=require(process.argv[1]); console.log(JSON.stringify(m.construct(JSON.parse(process.argv[2]))));'
        cert=json.loads(subprocess.check_output(['node','-e',command,str(HERE/'exterior_exact.js'),json.dumps(out['spectrum'])],text=True))
        return dict(out,status='SAT',branch='exterior',certificate=cert)
    u=tau/5;shifted=[v-u for v in l]
    if zero_trace(shifted):return dict(out,status='SAT',branch='Z',u=str(u),shifted=list(map(str,shifted)),matrix_generator='not implemented; add uI to a zero-trace realization')
    ref=reflection(l)
    if ref['status']=='SAT':return dict(out,status='SAT',branch='R',reflection=ref)
    core=solve_core(spectrum_poly(l).all_coeffs(),fast)
    status={'SAT':'SAT','UNSAT_TEMPLATE':'UNSAT'}.get(core['status'],'UNKNOWN')
    return dict(out,status=status,branch='C' if status=='SAT' else 'all_branches_rejected' if status=='UNSAT' else 'C_unresolved',reflection=ref,core=core)

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('spectrum',nargs=5);p.add_argument('--out',default='result.json');p.add_argument('--no-fast',action='store_true');a=p.parse_args()
    r0=solve(a.spectrum,not a.no_fast);Path(a.out).write_text(json.dumps(r0,indent=2));print('RESULT',r0['status'],r0['branch'],flush=True)
