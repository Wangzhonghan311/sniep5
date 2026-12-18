"""Extra tests by reviewer. Run with python -B audit.py, SymPy 1.14.0. No source edits."""
import sympy as S,sys,pathlib
from sympy.polys.rings import ring
import criterion as alg
def zero(expr):
    r=S.cancel(expr)
    if r!=0: raise ArithmeticError(r)
p,q,u,v,f,y,z,c=S.symbols('p q u v f y z c')
delta=q-p
P,Q=u+f-p,v+f-q
D=lambda s,t:(q+f)*s*s+(p+f)*t*t+2*c*s*t
wrong=(u+2*f-delta)*y**2+(v+2*f+delta)*z**2
diff=S.expand(D(y,z)-2*c*y*z+P*y*y+Q*z*z-wrong)
zero(diff-2*delta*(y*y-z*z))
print('4: detected wrong equality, actual - claimed =',S.factor(diff))
T=p+q+f
zero(T*(p*u+q*v)-q*u*(p-Q)-p*v*(q-P)-p*p*u-q*q*v-(q*u*Q+p*v*P+f*(p*u+q*v)))
zero(T*(p+q)/q+f-q-p-(p+p*p/q+f*(2+p/q)))
W=Q+delta
beta=p*W/Q
t=c/W
zero((D(1,t)-v*t**2-p*u/beta-2*f*t**2).subs(c**2,P*Q)-((delta+2*f)*Q+(q+f)*delta)/W)
zero((beta-p)-p*delta/Q)
print('4: (5) slack, interlacing lower bound and replacement (6) verified')
a,b,e,x,w,A,B,C,g=S.symbols('a b e x w A B C g')
M=S.Matrix([[a,x,0,0,z],[x,b,y,0,0],[0,y,c,w,0],[0,0,w,0,v],[z,0,0,v,e]])
X=S.Matrix([[0,0,1,A,0],[0,0,0,B,C],[1,0,0,0,2],[A,B,0,3,0],[0,C,2,0,4]])
# 2,3,4 here replaced by free certificate entries
X[2,4]=X[4,2]=S.Symbol('D');X[3,3],X[4,4]=S.symbols('E F')
t=a*v/(x*z);g=a/x;j=(x*x-a*b)/(x*w)
K=S.zeros(5);K[0,1],K[0,3],K[1,2],K[1,3]=-t,1,j,-g
K=K-K.T
R=K*M-M*K
rel={v:(A*x+B*b)/C,z:y/C,w:a*A+B*x}
# P02 = w-ty-xq; using Bw=x it vanishes as well.
for i in range(5):
    for k in range(i,5):
        if M[i,k]==0:
            zero(R[i,k].subs(rel).subs(A,(x/B-B*x)/a))
expr=t*(A*(3*x+(2*a-b)*g)+2*(a+b)*B+(2*b-a-c)*j)+g*y*(3*B*j+2)
zero((-S.trace((K*X-X*K)*R)/2-expr).subs(rel).subs(A,(x/B-B*x)/a))
print('5: simultaneous perturbation, including P02, verified')
R,U,b,c,d,H,L=S.symbols('R U b c d H lambda')
for fixed,adj in [(1,0),(0,S.Rational(1,2))]:
    for s,other in ((U-R,b),(b,U-R)):
        for t,neg in ((c,d),(d,c)):
            v=t-s+adj
            y2=s*t-adj*v
            X=fixed*(adj+v)+adj*v-y2-R*other+(R+other)*neg
            eq=fixed*(adj*v-y2)-v*X+R*other*neg
            even=(L-fixed)*((L-adj)*(L-v)-y2)-X*(L-v)
            odd=(L-adj)*(L+v)-y2
            rule={d:U-1+b-c}
            zero((even-(L-R)*(L-other)*(L+neg)+eq).subs(rule))
            zero(odd-(L-s)*(L+t))
            print('7: reflection',fixed,s,t,'degree',S.degree(eq,R),'leading',S.factor(S.Poly(eq,R).LC().subs(rule)))
A,B,D,E=S.symbols('A B D eta')
zero(((D-A)/(B-E)-(D-B)/(A-E))*A*B-D*(B-A) -
     (A-B)*(D*(A*B+(A-E)*(B-E))-A*B*(A+B-E))/((B-E)*(A-E)))
p,t,n,k=S.symbols('p tau n k')
q=1-p;n=p*q
u=1-t+2*n*t*t;h=1-t+n*t*t
zero((u-t*p)*(u-t*q)-(2*u-1)*h)
zero(p*(u-t*q)/u-(p-t*n/u))
zero(q*(u-t*p)/u-(q-t*n/u))
print('7: elimination and reconstruction identities verified')
D,n,u,k,z,s=S.symbols('D n u k z s')
s=6*z-2
K=2*z*z-z+3*D-n; J=z*z-2*n*z+2*D
L=2*u*D*(2*D+z*z)-2*n*D-(2*u-1)*D*k
N=8*D*D*n*u+(D+2*u*D*z-4*n*(u+1)*D)*k
D0=-4*z**3+3*z*z+2*K*z-J;n0=-z*z+2*z+2*K-3*J
zero(D0-s*D);zero(n0-s*n)
B=s*(2*u-1)*D;W=s*u*D
Z=2*W*(2*s*D+s*z*z)-2*s*s*n*D-L*s*s
zero(Z-k*s*B)
Z=k*s*B;Y=(W+s*D)*Z-2*W*s*D*B
zero(Y-s**2*D*B*((u+1)*k-2*u*D))
zero(s*n*Y**2-s*W*s*D*Z*(Z-s*D*B)-s**5*D**2*B**2*(n*((u+1)*k-2*u*D)**2-u*k*(k-D)))
zero(N*s**3*B-8*s*s*D*n*W*B-(s*s*D+2*W*z*s-4*s*n*(W+s*D))*Z)
print('8: F,G clearing denominators verified')
# Work directly in the unscaled polynomial ring, then homogenize by weight.
_,H,z,U,Q,C0=ring('H,z,U,Q,C0',S.QQ)
K=U*(U-1)-Q-H;J=(U-1)*H-U*Q-C0;L=U*C0+Q*H;N=C0*H
s=6*z-2;D=-4*z**3+3*z*z+2*K*z-J;n=-z*z+2*z+2*K-3*J
B=s*(z*z-z)+n;W=(D+B)/2
Z=2*W*(2*D+s*z*z)-2*n*D-L*s*s;Y=(W+D)*Z-2*W*D*B
F=n*Y**2-s*W*D*Z*(Z-D*B)
G=N*s**3*B-8*D*n*W*B-(D*s+2*W*z*s-4*n*(W+D))*Z
A=2*z+U-1;b=3*U-1
assert Y.coeff_wrt(H,3)==A*(b*b-3*A*A)
assert F.coeff_wrt(H,7)==-b*A*A*(b*b-3*A*A)**2
assert (F-n*Y**2).coeff_wrt(H,6)==-s*(A+b)*A**4*(2*A-b)
print('8: no identically zero F on a real z>1/2 fiber')
def coeffs(M,weight):
    assert max(2*i+j for i,j,*rest in M)==weight
    x=S.Symbol('x');u=U.as_expr()
    return [sum(S.Rational(val)*x**i*u**k*Q.as_expr()**m*C0.as_expr()**l
        for (i,j,k,m,l),val in M.items() if 2*i+j==weight-r) for r in range(4)]
f=coeffs(F,20);g=coeffs(G,11)
x=S.Symbol('x');u=U.as_expr()
zero(f[0]+144*(x-1)**2*(2*x**2+5*x+5)**2*((3*u-1)*x+1))
g1=S.cancel(g[0]/(x-1))
zero(g1-48*((6*u-2)*x**3+(15*u-1)*(x*x+x)+4))
dx=S.cancel(-g[1].subs(x,1)/g1.subs(x,1))
zero(dx+(u+4)/2)
for i in range(4):
    # Derivative along tangent. Y vanishes to second order, so no higher branch jets enter.
    jet=sum(S.diff(f[j],x,i-j).subs(x,1)*dx**(i-j)/S.factorial(i-j) for j in range(i+1))
    zero(jet-(34992*u**2 if i==3 else 0))
for M,weight,target in ((W,3,-3*u/2),(Z,6,-18*u),(Y,9,0)):
    rr=coeffs(M,weight);zero(rr[0].subs(x,1))
    zero(rr[1].subs(x,1)+dx*S.diff(rr[0],x).subs(x,1)-target)
lc=-2**58*3**30*u**5*(u-1)*(3*u-1)
zero(-34992*u**2*S.resultant(f[0],g1,x)-lc)
print('9: verified unscaled Res leading coefficient',lc)
for a in [(1000,363,350,-680,-747),(100,36,36,-72,-72),(9545,3808,2920,-6816,-7250)]:
    r,l,b,c,d=[S.Rational(i,sum(a)) for i in a];c,d=-c,-d
    f,g,*_=alg.polynomials(r,l,b,c,d)
    args={U.as_expr():r+l,Q.as_expr():c*d-b*(c+d),C0.as_expr():b*c*d}
    zero(F.as_expr().subs(args)-f.as_expr());zero(G.as_expr().subs(args)-g.as_expr())
    res=S.Poly(f.resultant(g).as_expr(),z.as_expr())
    assert res.degree()==98 and res.LC()==lc.subs(u,r+l)
    assert res.monic()==S.Poly(alg.integer_subresultants(f,g)[-1].as_expr(),z.as_expr(),domain=S.QQ).monic()
    print('9/10: exact projection and sign of leading term checked',a)
