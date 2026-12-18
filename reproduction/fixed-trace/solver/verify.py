"""Recompute algebra identities and sample exact decisions in result.md.

Run with python verify.py. Only SymPy is required.
"""
from collections import Counter
import sympy as s
from sympy.polys.rings import ring

from criterion import (decision, reflection, polynomials, integer_subresultants,
                       sign_test, RealEmbedding, HALF, Z, QQ, MonogenicFiniteExtension)


def check_trace_zero():
    a,b,c,d = s.symbols("a b c d")
    R = c+d-a-b
    M = (R**3+a**3+b**3-c**3-d**3)/3
    assert not s.expand(((R+a)*c-R*a-b*d)*(d-b)-M-R*a*c)


def check_path():
    a,b,c,d,e,f,h,p,q,x,y,z,w,l,m,n = s.symbols("a b c d e f h p q x y z w l m n")
    A = s.Matrix([[0,0,a,b,h],[0,p,0,c,d],[a,0,f,0,e],[b,c,0,q,0],[h,d,e,0,0]])
    X = s.Matrix([[l,x,0,0,0],[x,0,y,0,0],[0,y,m,z,0],[0,0,z,0,w],[0,0,0,w,n]])
    R = A*X-X*A
    u,v,H = a*a/p,e*e/q,a*e*h
    P,Q = u+f-p,v+f-q
    delta = q-p
    D = lambda i,j: (q+f)*i**2+(p+f)*j**2+2*c*i*j
    assert not s.expand(D(y,z)-u*y**2-v*z**2-2*f*(y*y+z*z)-delta*(y*y-z*z)
                        -(2*c*y*z-P*y*y-Q*z*z))
    assert not s.expand(D(z,y)-u*z**2-v*y**2-2*f*(y*y+z*z)-(u-v)*(y*y-z*z)
                        -(2*c*y*z-P*y*y-Q*z*z))
    R = R.subs({x:a*y/p,w:e*z/q,l:m+b*z/a,n:m+d*y/e})
    assert not s.expand(R[1,2]-c*z+P*y)
    assert not s.expand(R[2,3]+c*y-Q*z)
    assert not s.cancel((p*d*e*R[0,4]/y).subs(z,b*q*a*y/(d*p*e))
                        -a*e*(b*b-d*d)+h*(q*b*b-p*d*d))
    assert not s.cancel((a*q*R[0,3]/z).subs(c,Q*z/y)
                        -q*u*(p-Q)-H+q*b*b+a*q*b*m/z)
    assert not s.cancel((-e*p*R[1,4]/y).subs(c,P*y/z)
                        -p*v*(q-P)-H+p*d*d+e*p*d*m/y)


def check_second_variation():
    a,b,c,e,x,y,z,w,v,A,B,C,D,E,F,t,g,q = s.symbols("a b c e x y z w v A B C D E F t g q")
    M = s.Matrix([[a,x,0,0,z],[x,b,y,0,0],[0,y,c,w,0],[0,0,w,0,v],[z,0,0,v,e]])
    X = s.Matrix([[0,0,1,A,0],[0,0,0,B,C],[1,0,0,0,D],[A,B,0,E,0],[0,C,D,0,F]])
    K = s.zeros(5)
    K[0,1],K[0,3],K[1,2],K[1,3] = -t,1,q,-g
    K -= K.T
    P = K*M-M*K
    for i,j in [(3,3),(4,4),(0,3),(1,3),(1,4),(2,4)]:
        assert not s.cancel(P[i,j].subs({g:a/x,t:a*v/(x*z),q:(x*x-a*b)/(x*w)}))
    # The commutation relation ensures P[0,2]=0.
    P[0,2] = P[2,0] = 0
    expr = t*(A*(3*x+(2*a-b)*g)+2*(a+b)*B+(2*b-a-c)*q)+g*y*(3*B*q+2)
    diff = -s.trace((K*X-X*K)*P)/2-expr
    diff = diff.subs({g:a/x,t:a*v/(x*z),q:(x*x-a*b)/(x*w)})
    assert not s.cancel(diff.subs({w:a*A+B*x,v:(A*x+B*b)/C,z:y/C}))
    M = M.subs({a:0,b:0,c:0,e:0,x:1,y:1,z:1,w:1,v:1})
    X = X.subs({A:1,B:1,C:1,D:1,E:0,F:0})
    K = K.subs({q:1,t:1,g:0})
    K[2,4],K[4,2] = 1,-1
    P = K*M-M*K
    assert all(P[i,(i+2)%5] == 0 for i in range(5))
    assert -s.trace((K*X-X*K)*P) == 16


def check_cycle():
    # Verify (11) against a determinant, then (17) directly from (16).
    x,p,t,z = s.symbols("x p t z")
    q = 1-p
    w = s.symbols("w:5")
    M = s.diag(p,0,q,0,0)
    for i in range(5):
        M[i,(i+1)%5] = M[(i+1)%5,i] = w[i]

    def coefficients(a,b,c,d,e,prod):
        return (a+b+c+d+e-p*q, q*a+p*b+p*c+q*e+d,
                a*c+b*e+c*e+d*(a+b-p*q), d*(q*a+p*b)+2*prod)
    K,J,L,N = coefficients(*(v*v for v in w),s.prod(w))
    assert not s.expand(M.charpoly(x).as_expr()-(x**5-x**4-K*x**3+J*x*x+L*x-N))
    n = p*q
    u = 1-t+2*n*t*t
    h = 1-t+n*t*t
    d = (z*z-z+n)/(2*u-1)
    k = u*d/h
    a,b = k*(1-t*p),k*(1-t*q)
    c,e = (u*z-t*n)*(z-q)/(u-t*q), (u*z-t*n)*(z-p)/(u-t*p)
    prod = a*b*(z-t*n/u)
    assert not s.factor(prod*prod/(a*b*c*d*e)-1)
    K,J,L,N = coefficients(a,b,c,d,e,prod)
    expected = (2*z*z-z+3*d-n, z*z-2*n*z+2*d,
                2*u*d*(2*d+z*z)-2*n*d-(2*u-1)*d*k,
                8*d*d*n*u+d*(1+2*u*z-4*n*(u+1))*k)
    for actual, target in zip((K,J,L,N),expected):
        assert not s.factor(actual-target)


def check_resultant_degree():
    # Scale z=1/t and H=x/t^2 in (18), as in section 9.
    _,x,t,U,Q,C0 = ring("x,t,U,Q,C0", QQ)
    K = t*t*(U*(U-1)-Q)-x
    J = x*(U-1)-t*t*(U*Q+C0)
    L = t*t*U*C0+Q*x
    N = C0*x
    r = 6-2*t
    D = -4+3*t+2*K-t*J
    n = -1+2*t+2*K-3*J
    B = r*(1-t)+t*n
    W = (D+B)/2
    Z0 = 2*W*(2*D+r)-2*t*n*D-L*t*t*r*r
    Y = (W+D)*Z0-2*W*D*B
    F = n*Y**2-t*W*D*Z0*(Z0-D*B)*r
    G = N*t**3*r**3*B-8*D*n*W*B-(D*t*r+2*W*r-4*n*(W+D))*Z0
    f0,g0 = (v.evaluate(t,0).as_expr() for v in (F,G))
    a,b = x.as_expr(),U.as_expr()
    assert not s.expand(f0+144*(a-1)**2*(2*a*a+5*a+5)**2*((3*b-1)*a+1))
    assert not s.expand(g0-48*(a-1)*((6*b-2)*a**3+(15*b-1)*(a*a+a)+4))
    for poly,dx,dt in [(W,-1,-2*(b+1)),(Z0,12,-12*(b-2)),
                       (Y,-144,-72*(b+4)),(G,1728*b,864*b*(b+4))]:
        assert not s.expand(poly.evaluate(t,0).as_expr().diff(a).subs(a,1)-dx)
        assert not s.expand(poly.diff(t).evaluate(t,0).as_expr().subs(a,1)-dt)


def check_algebraic_signs():
    # Include a multiple root, an exact zero of a sign test, isolated endpoints
    # and the fallback in which both equations vanish identically.
    for m in [s.Poly(Z**2-2,Z,domain=QQ),s.Poly(3*Z-4,Z,domain=QQ)]:
        E = MonogenicFiniteExtension(m.monic())
        E.quo = E.exquo = lambda f,g: f/g
        R,H = ring("H",E)
        z = E.generator
        emb = RealEmbedding(m,m.intervals(inf=HALF,eps=s.Rational(1,100))[0][0])
        a,b = s.Integer(-2),s.Integer(2)
        cases = [
            (H-z,[H],[],True),
            (H+z,[H],[],False),
            (H**2-2,[H-z],[],m.degree()==1),
            (H**2-2,[H],[H-z],True),
            ((H-z)**2*(H+1)**3,[H],[H-z],True),
            (H*(H-2)*H**2,[H-1],[],True),
            (H**3-H,[H*(H-1)*(H+1)],[],False),
            (R.zero,[H-z,H-1],[2-H],True),
            (R.zero,[H-z,1-H],[2-H],False),
            (R.zero,[],[H-z,-H+z],True)]
        for P,st,wk,correct in cases:
            assert sign_test(P,st,wk+[H-a,b-H],a,b,emb.sign) == correct


def check_examples():
    for xs,ok in [
        ([0,0,0,0,0],True), ([1,1,0,0,-1],True),
        ([3,3,-2,-2,-2],False), ([100,35,34,-72,-72],True),
        ([100,40,20,-72,-88],True), ([100,40,40,-90,-90],False),
        ([100,36,36,-72,-72],False),
        ([9544,3809,2920,-6816,-7250],False),
        ([9545,3808,2920,-6816,-7250],True)]:
        bit, branch = decision(xs)
        assert bit == ok,(xs,branch)
        print(xs,bit,branch)
    # Independent reference check with paper E, Thm 1.1 and Cor 1.2.
    counts = Counter()
    for r in (10,12,15,16,18,20,21,22,24):
        for a in range(r+1):
            for t in range(r+1):
                xs = [r,a,a,-t,-t]
                if not 0 < sum(xs) < a:
                    continue
                bit, branch = decision(xs)
                assert bit == (r*r >= 4*a*t or r+a >= 2*t), xs
                counts[(branch,bit)] += 1
                if counts[("(19)",False)] == 20:
                    print("Repeated-pair sample",counts)
                    return


if __name__ == "__main__":
    for test in (check_trace_zero, check_path, check_second_variation, check_cycle,
                 check_resultant_degree, check_algebraic_signs, check_examples):
        test()
        print(test.__name__, "OK")
