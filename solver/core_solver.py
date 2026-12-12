"""Strict Branch C decision for a monic quintic with rational coefficients.
Raw resultant interpolation + S1 fast path + exact gcd/Hermite fallback.
Not a global SNIEP5 solver. No floats used to accept/reject.
"""
from pathlib import Path
import sys,json,time
from math import comb,lcm
import sympy as s
from sympy.polys.rings import ring
from sympy.polys.domains import QQ,ZZ
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),str(HERE/'source')]
from hermite_fiber import OrderedField,count_positive_roots,delta_fiber
from dyadic_fiber import Dyadic, coeff, scale, integer_coeff, exactsign, homogeneous_zero, to_frac
from fractions import Fraction

def pol(j,t,e2,e3,e4,e5):
    d=6*j+t; G=4*d; v=j+t/2
    Z=4*t*j*v-2*t**3+8*t*e2-12*e3
    pn=t*t*d-Z; Nn=4*j*j*d-Z
    Bn=(pn-G*e2-2*G*j*v)/3
    Xn=(Bn+G*j*v)**2-Z*G*v*v-pn*Bn+Bn*Bn-e4*G*G
    dn=(Bn+Nn)*(Bn*Nn+Xn); Jn=dn+2*Bn*(Xn-Nn*Nn)
    H=t*Nn*(e5*G*G-Bn*t*(Bn+Nn))*G-4*Bn*Z*(Xn-Nn*Nn)-dn*(t*j*G+2*Z)
    K=pn*Jn*Jn-2*Bn*Xn*t*t*dn*G
    return H,K,[j,Z,pn,Nn,Bn-Nn,Xn,t*t*dn*G-2*pn*Jn]

def shift(c,u,domain):
    return [(-1)**k*sum((domain.convert(c[i])*comb(5-i,5-k)*u**(k-i) for i in range(k+1)),domain.zero) for k in range(1,6)]

def spectrum_poly(l):
    x=s.Symbol('x');return s.Poly(s.prod(x-s.Rational(a) for a in l),x,domain=s.QQ)

def coefficient_polynomials(c):
    R,j,u=ring('j,u',QQ);U,v=ring('u',QQ)
    es=shift(c,u,QQ);H,K,gs=pol(j,*es)
    assert H.degree(j)==11 and K.degree(j)==20
    assert max(map(sum,H))<=12 and max(map(sum,K))<=21
    def integerize(f):return f*lcm(*(int(q.denominator) for q in f.values()))
    H,K=integerize(H),integerize(K)
    def jp(f):return [U.from_dict({(b,):q for (a,b),q in f.items() if a==i}) for i in range(f.degree(j)+1)]
    t,e2,e3,*_=es;delta=jp(-20*t**3/9+8*t*e2-12*e3)[0]
    return U,v,jp(H),jp(K),list(map(jp,gs)),jp(t)[0],delta

def interp(U,v,nodes,values):
    out=U.zero;basis=U.one
    for a,b in zip(nodes,values):
        out+=basis*((b-out.evaluate(v,a))/basis.evaluate(v,a));basis*=v-a
    return out

def projection(c,fast=True):
    U,v,hc,kc,gc,t,delta=coefficient_polynomials(c);J,x=ring('j',ZZ)
    def specialize(f,a):return J.from_dict({(i,):ZZ(p.evaluate(v,a)) for i,p in enumerate(f) if p.evaluate(v,a)})
    nodes=[];rs=[];lin_nodes=[];cs=[];ds=[]
    for a in range(300):
        if not t.evaluate(v,a):continue
        hh,kk=specialize(hc,a),specialize(kc,a)
        seq=kk.subresultants(hh)
        regular=[f.degree() for f in seq]==[20]+list(range(11,-1,-1))
        if len(nodes)<252:
            r=QQ(seq[-1].get((0,),0)) if regular else QQ(kk.resultant(hh));nodes.append(a);rs.append(r)
        if fast and len(lin_nodes)<221 and regular:
            lin_nodes.append(a);cs.append(QQ(seq[-2].get((0,),0)));ds.append(QQ(seq[-2].get((1,),0)))
        if len(nodes)==252 and (not fast or len(lin_nodes)==221):break
    assert len(nodes)==252
    raw=interp(U,v,nodes,rs);assert raw.degree()==251
    quotient,remainder=divmod(raw,t**20*delta**29)
    # Include delta-zero fibers to test admissible common roots away from D0=0.
    if remainder:active=raw;mode='raw251'
    else:
        assert quotient.degree()==144
        active=quotient*delta;mode='quotient144_plus_delta'
    C=D=None
    if fast and len(lin_nodes)==221:
        C=interp(U,v,lin_nodes,cs);D=interp(U,v,lin_nodes[:220],ds[:220])
        assert C.degree()<=220 and D.degree()<=219
        assert D.evaluate(v,lin_nodes[-1])==ds[-1]
    return U,v,hc,kc,gc,t,delta,active,C,D,mode

class IsolatedField:
    """QQ(alpha) with a specified irreducible polynomial and an exact root interval.
    Does not require alpha to be an unscaled CRootOf object.
    """
    def __init__(self, f, iv):
        self.f=f;self.lo,self.hi=iv
        self.alpha=next(a for a in f.real_roots(radicals=False) if self.lo<a<self.hi)
        self.K=s.QQ.algebraic_field((f.as_expr(),self.alpha))
    def sign(self,a):
        if not a:return 0
        coeffs=[s.Rational(c) for c in a.to_list()]
        while True:
            lo=hi=s.S.Zero
            for c in coeffs:
                z=[lo*self.lo,lo*self.hi,hi*self.lo,hi*self.hi];lo=min(z)+c;hi=max(z)+c
            if lo>0:return 1
            if hi<0:return -1
            self.lo,self.hi=self.f.refine_root(self.lo,self.hi,steps=16,check_sqf=False)


def safe_linear_check(f,lo,hi,N,D,gs):
    """Refine *inside* the original isolating interval; interval evaluation is outward.
    A failed precision attempt falls through to the full ordered-field solver.
    """
    lo,hi=to_frac(lo),to_frac(hi);fi=integer_coeff(f)
    ni,di=scale([coeff(N),coeff(D)]);gg=[(scale([coeff(p) for p in g]),op) for g,op in gs]
    sl=exactsign(fi,lo.numerator,lo.denominator);sh=exactsign(fi,hi.numerator,hi.denominator)
    assert lo==hi or sl*sh==-1
    A=Dyadic(4096);last=None
    for k in range(1025):
        if k%16==0 or lo==hi or k==1024:
            z=(A.point(lo)[0],A.point(hi)[1]);jj=A.div(A.eval(ni,z),A.eval(di,z))
            if jj is not None:
                signs=[]
                for g,op in gg:
                    v=(0,0)
                    for p in g:v=A.add(A.mul(v,jj),A.eval(p,z))
                    sg=1 if v[0]>0 else -1 if v[1]<0 else 0 if v==(0,0) else None
                    signs.append(sg)
                if any(v in (-1,0) for v in signs):return dict(status='UNSAT_GUARD',steps=k,signs=signs)
                if all(v==1 for v in signs):return dict(status='SAT',steps=k,signs=signs,precision=4096,u_interval_refined=[str(lo),str(hi)],j_dyadic=list(map(str,jj)))
                last=signs
            if lo==hi or k==1024:break
        m=(lo+hi)/2;sm=exactsign(fi,m.numerator,m.denominator)
        if sm==0:lo=hi=m
        elif sm==sl:lo=m
        else:hi=m
    return {'status':'UNKNOWN_INTERVAL_SIGN','signs':last}

def general_fiber(c,alpha=None,*,f=None,iv=None):
    if f is not None:
        F=IsolatedField(f,iv);K=F.K;a=K.unit
    else:
        F=OrderedField(None if alpha.is_Rational else alpha);K=F.K
        a=K.convert(alpha) if alpha.is_Rational else K.from_sympy(alpha)
    es=shift(c,a,K);t,e2,e3,*_=es
    assert F.sign(t)>0
    delta=-K(20)/9*t**3+8*t*e2-12*e3
    R,j=ring('j',K);H,Kp,gs=pol(j,*es)
    rawg=H.gcd(Kp).monic()
    if not delta:
        g,n=delta_fiber(es,F)
        n2=count_positive_roots(rawg,[(p,True) for p in gs],F);assert n==n2
        method='delta_gcd_hermite'
    else:
        g=rawg;n=count_positive_roots(g,[(p,True) for p in gs],F);method='general_gcd_hermite'
    out={'status':'SAT' if n else 'UNSAT_FIBER','method':method,'raw_gcd_degree':rawg.degree(),'gcd_degree':g.degree(),'admissible_roots':n,'gcd':str(g.as_expr())}
    if n and g.degree()==1:
        val=-g.get((0,),K.zero)/g.get((1,),K.one);out['j_exact']=str(K.to_sympy(val))
    return out

def solve(c,fast=True):
    start=time.perf_counter();c=list(map(s.Rational,c))
    if len(c)!=6 or c[0]!=1:raise ValueError('monic quintic required')
    tau=-c[1]
    if tau<=0:return {'status':'UNSAT_TEMPLATE','reason':'no positive trace shift'}
    upper=tau/5
    U0,v0,_,_,_,_,delta0=coefficient_polynomials(c)
    dp=s.Poly(delta0.as_expr(),s.Symbol('u'),domain=s.QQ)
    records=[];checked=set()
    for f,_ in dp.factor_list()[1]:
        for (lo,hi),_ in f.intervals(inf=0,sup=upper,eps=s.Rational(1,10**8)):
            if lo==hi==upper:continue
            begin=time.perf_counter()
            rec=general_fiber(c,lo) if lo==hi else general_fiber(c,f=f,iv=(lo,hi))
            rec.update(u_interval=[str(lo),str(hi)],u_polynomial_desc=list(map(str,f.all_coeffs())),factor_degree=f.degree(),seconds=round(time.perf_counter()-begin,5))
            records.append(rec);print('early delta fiber',rec['status'],rec['method'],flush=True)
            if rec['status']=='SAT':return {'status':'SAT','scope':'C template only','charpoly':list(map(str,c)),'projection':'delta_early','records':records,'seconds':round(time.perf_counter()-start,4)}
        checked.add(f.monic().as_expr())
    # The endpoint u=0 may itself give a witness; it must not be lost between polls.
    if dp.eval(0)!=0:
        rec=general_fiber(c,s.S.Zero)
        rec.update(u_interval=['0','0'],u_polynomial_desc=['1','0'],factor_degree=1)
        records.append(rec)
        if rec['status']=='SAT':return {'status':'SAT','scope':'C template only','charpoly':list(map(str,c)),'projection':'endpoint_early','records':records,'seconds':round(time.perf_counter()-start,4)}
    checked.add(s.Symbol('u'))
    U,v,hc,kc,gc,t,delta,proj,C,D,mode=projection(c,fast)
    x=s.Symbol('u');sp=s.Poly(proj.as_expr(),x,domain=s.QQ).sqf_part().clear_denoms()[1].primitive()[1]
    print('projection',mode,'squarefree degree',sp.degree(),'seconds',round(time.perf_counter()-start,3),flush=True)
    factors=sp.factor_list()[1]
    for f,_ in factors:
        if f.monic().as_expr() in checked:continue
        ivs=f.intervals(inf=0,sup=upper,eps=s.Rational(1,10**8));fR=U.from_expr(f.as_expr())
        for (lo,hi),_ in ivs:
            if lo==hi==upper:continue
            begin=time.perf_counter();rec=None
            if lo==hi:rec=general_fiber(c,lo)
            elif D is not None and D%fR:
                nr=(-C)%fR;dr=D%fR
                gs=[([a%fR for a in reversed(g)],'>') for g in gc]
                rec=safe_linear_check(fR,lo,hi,nr,dr,gs)
                if rec['status']=='SAT':
                    rec['method']='S1_exact_interval';rec['j_rational_function']={'numerator_lowfirst':[str(nr.get((i,),0)) for i in range(nr.degree()+1)] if nr else ['0'],'denominator_lowfirst':[str(dr.get((i,),0)) for i in range(dr.degree()+1)]}
                elif rec['status']=='UNSAT_GUARD':rec['method']='S1_exact_interval'
                else:rec=None
            if rec is None:
                rec=general_fiber(c,f=f,iv=(lo,hi))
            rec.update({'u_interval':[str(lo),str(hi)],'u_polynomial_desc':[str(v) for v in f.all_coeffs()],'factor_degree':f.degree(),'seconds':round(time.perf_counter()-begin,5)})
            records.append(rec)
            print('fiber',rec['status'],rec['method'],'degree',f.degree(),'seconds',rec['seconds'],flush=True)
            if rec['status']=='SAT':return {'status':'SAT','scope':'C template only','charpoly':list(map(str,c)),'projection':mode,'records':records,'seconds':round(time.perf_counter()-start,4)}
    return {'status':'UNSAT_TEMPLATE','scope':'C template only','charpoly':list(map(str,c)),'projection':mode,'records':records,'seconds':round(time.perf_counter()-start,4)}

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--coeff',nargs=6);p.add_argument('--spectrum',nargs=5);p.add_argument('--no-fast',action='store_true');p.add_argument('--out',default='core_result.json');a=p.parse_args()
    if bool(a.coeff)==bool(a.spectrum):p.error('choose exactly one of --coeff and --spectrum')
    c=a.coeff or spectrum_poly(a.spectrum).all_coeffs();r=solve(c,not a.no_fast)
    Path(a.out).write_text(json.dumps(r,indent=2));print('RESULT',r['status'],r.get('seconds'),flush=True)
