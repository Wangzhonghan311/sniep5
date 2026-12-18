"""Reviewer addition. Test the degree-45 divisor and retained roots (SymPy 1.14).
Use python -B quotient.py. All tests are exact, no tolerance."""
from pathlib import Path
import sys
import sympy as s
import criterion as alg
U,Q,C,z,n=s.symbols('U Q C z n')
A=2*z+U-1;b=3*U-1;r=6*z-2; alpha=A/b
H=(-z*z+2*z+2*U*(U-1)+(3*U-2)*Q+3*C-r*n)/b
K=U*(U-1)-Q-H
D=s.cancel((K-2*z*z+z+n)/3)
B=z*z-z+n; W=(D+B)/2; L=U*C+Q*H
Z=2*W*(2*D+z*z)-2*n*D-L
Y=(W+D)*Z-2*W*D*B
F=n*Y**2-W*D*Z*(Z-D*B)
G=C*H*B-8*D*n*W*B-(D+2*W*z-4*n*(W+D))*Z
n0=z-z*z
def zero(v):
    if s.cancel(v)!=0:raise ValueError(s.factor(v))
zero((-4*z**3+3*z*z+2*K*z-((U-1)*H-U*Q-C))-r*D)
zero(-z*z+2*z+2*K-3*((U-1)*H-U*Q-C)-r*n)
zero(s.diff(D,n)-alpha)
d0=s.cancel(D.subs(n,n0))
t0=s.cancel(Z.subs(n,n0))
assert s.degree(d0,z)==3 and s.degree(t0,z)==6
zero(s.Poly(d0,z).LC()+2/b);zero(s.Poly(t0,z).LC()-8/b**2)
# Treat D,Z independently to avoid an expensive expansion.
d,t,h=s.symbols('d t h')
w=(d+B)/2
yf=(w+d)*t-2*w*d*B
ff=n*yf**2-w*d*t*(t-d*B)
gg=C*h*B-8*d*n*w*B-(d+2*w*z-4*n*(w+d))*t
zero(ff.subs(n,n0)-(9*n0-2)*d*d*t*t/4)
zero(gg.subs(n,n0)+(1+z-6*n0)*d*t)
for v in (d,n,t):
    assert s.denom(s.cancel(s.diff(ff,v).subs(n,n0)/(d*t))).is_number
print('B=0: orders 2 and 1, derivative, degrees 3 and 6 verified')
m=s.symbols('m')
# Reversal with Dhat, Zhat standing for mD, m^2 Z.
bh=1+m*(z*z-z);wh=(d+bh)/2;yh=(wh+d)*t-2*wh*d*bh
fh=yh**2-m*wh*d*t*(t-d*bh)
gh=C*h*bh*m*m-8*d*wh*bh-(m*d+2*m*wh*z-4*(wh+d))*t
for a in (yh,fh,gh):
    print('reversed at m=0:',s.factor(a.subs({d:alpha,t:2*alpha**2,m:0})))
zero(gh.subs({d:alpha,t:2*alpha**2,m:0})-4*alpha*(3*alpha**2-1))
zero(yh.subs({d:alpha,t:2*alpha**2,m:0})-alpha*(3*alpha**2-1))
for k in (d,t,m):
    zero(s.diff(gh-4*yh,k).subs({d:0,t:0,m:0}))
slope=(2*s.diff(Z,n)-4*D).subs({n:0,z:(1-U)/2})
zero(slope-(8*C+4*Q*(U-1)-(U-1)**3)/(2*b))
print('reversal: first jet and generic transverse derivative verified')
if __name__=='__main__':
    for spec in [(1000,363,350,-680,-747),(9545,3808,2920,-6816,-7250),(100,36,36,-72,-72),(200,100,99,-154,-155),(4,2,2,-3,-4),(7,3,2,-5,-6),(8,3,2,-5,-7)]:
        R,a,j,c,e=[s.Rational(i,sum(spec)) for i in spec]; c,e=-c,-e
        args={U:R+a,Q:c*e-j*(c+e),C:j*c*e}
        f0,g0,*_=alg.polynomials(R,a,j,c,e)
        ff1=s.Poly(F.subs(args),n,z,domain=s.QQ);gg1=s.Poly(G.subs(args),n,z,domain=s.QQ)
        res=s.Poly(ff1.resultant(gg1).as_expr(),z,domain=s.QQ)
        original=s.Poly(alg.integer_subresultants(f0,g0)[-1].as_expr(),z,domain=s.QQ)
        assert original.monic()==(res*s.Poly(r**28,z,domain=s.QQ)).monic()
        divisor=s.Poly(((3*z-1)*A**4*(3*A**2-b*b)*(d0*t0)**2).subs(args),z,domain=s.QQ)
        reduced=res.exquo(divisor)
        assert reduced.degree()==45
        print(spec, 'degree',original.degree(),res.degree(),reduced.degree(),
              'distinct roots z>1/2',len([iv for iv,k in reduced.intervals(inf=s.Rational(1,2)) if iv[1]>s.Rational(1,2)]))
