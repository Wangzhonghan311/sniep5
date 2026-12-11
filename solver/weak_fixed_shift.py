"""Auxiliary fixed-trace test for weak complementary pairs at zero shift.

B_n - N_n >= 0 and X_n >= 0 include the nonextreme endpoint k = b.
Theorem 1.1 uses strict inequalities for both guards. Use core_solver.py
for its shifted Branch C predicate and sniep5.py for the global decision.
The weak and strict solve() routines are not interchangeable.
"""
import sympy as s
from time import perf_counter
from itertools import combinations
j=s.Symbol('j');u=s.Symbol('u'); R=s.Rational

def polynomials(t,e2,e3,e4,e5):
    # Common denominator G=4(6j+t), positive in the domain.
    d=6*j+t; G=4*d; v=j+t/2
    Z=4*t*j*v-2*t**3+8*t*e2-12*e3 # h^2=Z/d
    pn=t*t*d-Z # ab=pn/G
    Nn=4*j*j*d-Z
    Bn=(pn-G*e2-2*G*j*v)/3
    Xn=(Bn+G*j*v)**2-Z*G*v*v-pn*Bn+Bn*Bn-e4*G*G
    dn=(Bn+Nn)*(Bn*Nn+Xn)
    Jn=dn+2*Bn*(Xn-Nn*Nn)
    Hn=t*Nn*(e5*G*G-Bn*t*(Bn+Nn))*G-4*Bn*Z*(Xn-Nn*Nn)-dn*(t*j*G+2*Z)
    Kn=pn*Jn*Jn-2*Bn*Xn*t*t*dn*G
    # Equality in the two weak guards is intentional for this auxiliary test.
    guards=[(j,'>'),(Z,'>'),(pn,'>'),(Nn,'>'),(Bn-Nn,'>='),(Xn,'>='),(t*t*dn*G-2*pn*Jn,'>')]
    return Hn,Kn,guards,(d,G,Z,pn,Nn,Bn,Xn,dn,Jn)

def sign_at_root(F,iv,P):
    if P.is_zero:return 0,iv
    lo,hi=iv
    if lo==hi:return int(s.sign(P.eval(lo))),iv
    G=s.gcd(F,P)
    if G.degree()>0 and G.count_roots(lo,hi):return 0,iv
    while P.count_roots(lo,hi):lo,hi=F.refine_root(lo,hi,steps=8,check_sqf=False)
    return int(s.sign(P.eval(lo))),(lo,hi)

def solve(*coeff):
    t,e2,e3,e4,e5=map(R,coeff);assert t>0
    H,K,guards,data=polynomials(t,e2,e3,e4,e5)
    pp=lambda p:s.Poly(p,j,domain=s.QQ)
    H,K=pp(H),pp(K)
    assert H.degree()==11 and H.LC()==-49152*t # checked symbolically in verify script
    F=s.gcd(H,K).sqf_part().monic()
    # Remove rational roots from polynomial before isolating irrational roots.
    rr=list(F.ground_roots()); I=F
    for r in rr:I=I.exquo(pp(j-r))
    roots=[(r,r) for r in rr]
    if I.degree()>0:
        for iv,m in I.intervals(eps=R(1,10**10)):
            lo,hi=iv
            while any(lo<=r<=hi for r in rr):lo,hi=I.refine_root(lo,hi,steps=8,check_sqf=False)
            roots.append((lo,hi))
    witnesses=[]
    for iv in roots:
        accepted=True
        for g,op in guards:
            val,iv=sign_at_root(F,iv,pp(g))
            if val<0 or (val==0 and op=='>'):accepted=False;break
        if accepted:
            witness={'j_interval':list(map(str,iv))}
            if iv[0]==iv[1]:
                d,G,Z,pn,Nn,Bn,Xn,dn,Jn=[s.cancel(v.subs(j,iv[0])) if hasattr(v,'subs') else v for v in data]
                z=Z/d; p=pn/G; N=Nn/G; B=Bn/G; X=Xn/G**2; den=dn/G**3; J=Jn/G**3
                c=t/2-p*J/(t*den); h=s.sqrt(z);k=c-h/2;L=iv[0]+h/2;a=(t+h)/2;b=(t-h)/2
                A=b*(k+L)*(L-h)/k;C=a*(k+L)*L/(k+h);D=B-N*(b-k)/(k+h);E=B-N*(b-k)/k
                # Verify all elementary coefficients directly from reconstructed matrix parameters.
                rec=[a+b,a*b-A-B-C-D-E,-(b*(A+E)+a*(C+D)+t*B),(A+E)*(C+D)-(D-B)*(E-B)-a*b*B+B*B,B*(a*D+b*E)+2*D*E*(k+L)]
                assert all(s.simplify(x-y)==0 for x,y in zip(rec,coeff))
                assert s.simplify((k+L)**2*D*E-A*B*C)==0
                witness.update(h2=str(z),h=str(h),k=str(k),L=str(L),edges2=list(map(str,[A,B,C,D,E])))
            witnesses.append(witness)
    return dict(status='SAT' if witnesses else 'UNSAT',degrees=[H.degree(),K.degree()],gcd_degree=F.degree(),gcd=str(F.as_expr()),witnesses=witnesses)

def spectrum_coeffs(a,b,A,B,C,D,E,l):
    return [a+b,a*b-A-B-C-D-E,-(b*(A+E)+a*(C+D)+(a+b)*B),(A+E)*(C+D)-(D-B)*(E-B)-a*b*B+B*B,B*(a*D+b*E)+2*D*E*l]

def run_tests():
    cases=[('generic1',2,1,23,50,R(46,3),R(140,3),35,R(23,7)),('generic2',2,1,45,100,R(80,3),R(280,3),70,R(30,7)),('generic3',2,1,74,R(500,3),R(370,9),R(1400,9),R(350,3),R(37,7)),('diverse1','7/6','1','665/9','3875/18','28861/468','21700/117','1550/9','133/24'),('diverse2','6/5','1','109','390','5668/75','1040/3','312','109/20'),('diverse3','5/4','1','1385/4','1680','29085/272','27300/17','1365','277/52'),('diverse4','9/7','1','2105/14','555','15577/196','2035/4','6105/14','421/77'),('diverse5','4/3','1','575/3','720','736/9','672','560','115/21')]
    for name,*raw in cases:
        coeff=spectrum_coeffs(*map(R,raw));start=perf_counter();res=solve(*coeff);assert res['status']=='SAT',(name,res)
        x=s.Symbol('x');f=s.Poly(x**5-coeff[0]*x**4+coeff[1]*x**3-coeff[2]*x*x+coeff[3]*x-coeff[4],x)
        assert f.count_roots(coeff[0],s.oo)==3 and f.count_roots(-s.oo,0)==2 and f.eval(coeff[0])!=0 and f.eval(0)!=0
        print(name,res,'seconds',round(perf_counter()-start,4),flush=True)
    # exact algebraic inputs from rational spectrum (known feasible but not in this template)
    ls=list(map(R,['1','.36','.33','-.71','-.76'])); coeff=[sum(s.prod(p) for p in combinations(ls,i)) for i in range(1,6)]
    start=perf_counter();res=solve(*coeff);assert res['status']=='UNSAT';print('known feasible, this template only',res,'seconds',round(perf_counter()-start,4),flush=True)
    # A missing-certificate endpoint is not in the all-chord branch.
    res=solve(3,-90,-184,1800,3600);print('missing-chord endpoint outside strict low trace',res,flush=True)
if __name__=='__main__':run_tests()
