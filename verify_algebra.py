#!/usr/bin/env python3
"""Exact symbolic checks for the identities in Sections 4–9 of the manuscript."""
import sympy as s

N_CHECKS=0

def eq(label, value, wanted=0):
    global N_CHECKS
    value=s.cancel(value-wanted)
    if value != 0:
        raise ValueError(f"{label}: nonzero residual {s.factor(value)}")
    N_CHECKS+=1
    print('PASS',label,flush=True)

def cycle(diag,weights):
    M=s.diag(*diag)
    for i,w in enumerate(weights):M[i,(i+1)%5]=M[(i+1)%5,i]=w
    return M

def check_H_pattern():
    a, b, c, f, T, x, y, h = s.symbols('a b c f T x y h', positive=True)
    U = a*x - f*T**2*y
    # The (0,3), (1,4), and (0,4) commutator entries after d=v_0=1.
    k = s.Symbol('k')
    Y = s.Matrix([[k+b*T*y/a, 1, 0, 0, 0], [1, 0, x, 0, 0],
                  [0, x, k, T*y, 0], [0, 0, T*y, 0, T],
                  [0, 0, 0, T, k+b*x/(T*f)]])
    M = s.Matrix([[0, 0, a, b, c], [0, a*x, 0, 1, b/T],
                  [a, 0, h, 0, f], [b, 1, 0, f*y, 0], [c, b/T, f, 0, 0]])
    comm = M*Y-Y*M
    linear = s.Matrix([[a*T, -T*y, -a], [f*T**2, -x, -f*T], [U, 0, 0]])
    rhs = s.Matrix([a-a**2*T*y, f*T**3-f**2*T**2*x, a*f*(1-T**2)])
    residual = linear*s.Matrix([c, b**2, b*k])-rhs
    for i, entry in enumerate([a*comm[0, 3], -f*T**2*comm[1, 4], a*f*T*comm[0, 4]/b]):
        eq(f'H commutator to linear equation {i}', residual[i], entry)
    eq('H linear determinant', linear.det(), -U**2)
    csol = a*f*(1-T**2)/U
    Bsol = a*f*T*(-a*T*y+f*T*x-T**2+1)/U
    Jsol = (a**2*T*x*y-a*f*T**3+a*f*T-a*x-f**2*T**3*x*y+f*T**4*y)/U
    for i, value in enumerate(linear*s.Matrix([csol, Bsol, Jsol])-rhs):
        eq(f'H linear solution row {i}', value)
    af = {a: (T*y-h*x)/(1-x**2), f: (x-h*T*y)/(T*(1-y**2))}
    D = (1-x**2)*(1-y**2)
    F1 = h*T*(1-x**2*y**2)-x*y*(T**2*(1-y**2)+1-x**2)
    F3 = h*x*y*(T**2*(1-x**2)-(1-y**2))-T*(x**2-y**2)*(1-x**2-y**2)
    eq('H U at T=1', U.subs(af).subs(T, 1), (x**2-y**2)*(x*y-h)/D)
    eq('H J at h=0', Jsol.subs(af).subs(h, 0),
       -(1-x**2-y**2)*(T**2*(1-y**2)+1-x**2)/D)
    eq('H factorization of J', (Jsol*U).subs(af)*D**2 + F1*F3)
    eq('H F3 identity', (U-a*(x**2-y**2)/x).subs(af), y*F3/(x*D))
    eq('H F1 identity', F1, (-T*D*(a*x+f*y-h)).subs(af))
    R = 1-x**2*y**2
    h1 = x*y*(T**2*(1-y**2)+1-x**2)/(T*R)
    eq('H F1 endpoint', F1.subs(h, h1))
    for label, expression, expected in [
        ('a', a, y*(T**2-x**2)/(T*R)), ('f', f, x*(1-T**2*y**2)/(T*R)),
        ('U', U, x*y*(T**4*y**2-x**2)/(T*R)),
        ('fx-ay', f*x-a*y, (x**2*(1+y**2)-T**2*y**2*(1+x**2))/(T*R)),
    ]:
        eq('H F1=0 '+label, expression.subs(af).subs(h, h1), expected)
    eq('H be-c', Bsol/T-csol, a*f*T*(f*x-a*y)/U)
    e = s.Symbol('e')
    M0 = M-s.diag(*M.diagonal())
    M0[1,4] = M0[4,1] = e
    eq('H zero-diagonal determinant', M0.det(), 2*a*f*(b*e-c))
    p, d = s.symbols('p d')
    tau = 2*p+h
    eq('H odd block determinant bound', (tau+c)*(tau+d-p)-(p+c-d)*(p+d-h),
       (p+d)**2+4*p*h+h**2+2*h*c)


def check_zero_diagonal_certificate():
    weights = s.symbols('w0:5', positive=True)
    W = s.prod(weights)
    z = s.symbols('z0:5', positive=True)
    a, b, c, d, e = z
    S = s.zeros(5)
    for i in range(5):
        A, B, C, D, E = z[i:]+z[:i]
        S[i, i] = A+B+C-D+E+C*D*E/(A*B)
        k, l = (i+1)%5, (i+2)%5
        S[i, k] = S[k, i] = -A-B-C-D*E/B
        S[i, l] = S[l, i] = B+C
    eq('q0 principal minor', S[:4, :4].det(method='domain-ge'),
       4*(a+e)**2*(a*c+a*d+b*d+b*e+c*e))

    def directions(P, R):
        p0, p1, p2, p3, p4 = P
        return (R, R+p0-p1+p3-p4, R-p2+p3, R+p0-p1, R+p0-p2+p3-p4)

    def diagonal(z, r, i):
        return z[i]*z[(i+1)%5]*r[(i+1)%5]-z[i-2]*z[i-1]*r[i-1]

    Y = cycle([0]*5, weights)
    M = Y**2  # The scalar cI commutes with every K.
    squares = [w**2 for w in weights]
    S_w = S.xreplace(dict(zip(z, squares)))
    derivatives = []
    # [K,M] is linear, and the trace identity is quadratic in (P_0,...,P_4,R).
    # Evaluate every basis direction and every polarized cross coefficient.
    for k in range(6):
        basis = s.eye(6)[:, k]
        P = list(basis[:5])
        r = directions(P, basis[5])
        K = s.zeros(5)
        for i in range(5):
            t = sum((-1)**v*P[(i+v)%5]/(squares[(i+v)%5]*squares[(i+v+1)%5])
                    for v in range(5))/2
            edge, chord = weights[i]*t, weights[i-1]*weights[i]*r[i]/W
            left, right = (i-1)%5, (i+1)%5
            K[i, right], K[right, i] = edge, -edge
            K[left, right], K[right, left] = chord, -chord
        H = K*M-M*K
        for i in range(5):
            eq(f'q0 direction {k}, edge {i}', H[i, (i+1)%5])
            eq(f'q0 direction {k}, diagonal {i}', H[i, i], 2*diagonal(squares, r, i)/W)
        derivatives.append((K*Y-Y*K).applyfunc(s.cancel))
    for k, L in enumerate(derivatives):
        for l in range(k+1):
            other = derivatives[l]
            entry = W*s.trace(Y*(L*other+other*L))/4
            eq(f'q0 polarized trace {k},{l}', entry, S_w[k, l] if k<5 else 0)

    cases = [
        ((0,2), (a,a,e,a**2/e,e), (0,1,1,0,0,0), (0,1,1,-1,-1,0),
         -4*a**2*(2*a-e)/e),
        ((0,1,2), (a,b,a,d,b), ((a+b-d)/(b-d),(a-d)/(b-d),0,0,1,0),
         (-1,0,0,0,0,1), -4*(d-a)*(d-b)*(d+a)*(d+b)/(b-d)**2),
        ((0,1,3), (a,b,c,a+b-c,b), (0,1,1,1,0,0), (1,0,0,0,1,0), -(a-b)**2),
        ((0,1,2,3), (a,b,a,b,b), (1,1,1,1,1,0), (a/b-1,a/b-1,0,0,0,1),
         -4*(a-b)**4/b**2),
    ]
    for zeros, values, v1, v2, determinant in cases:
        for k, v in enumerate([v1, v2]):
            r = directions(v[:5], v[5])
            for i in zeros:
                eq(f'q0 zeros {zeros}, direction {k}, D_{i}', diagonal(values, r, i))
        plane = s.Matrix([v1[:5], v2[:5]]).T
        form = plane.T*S.xreplace(dict(zip(z, values)))*plane
        eq(f'q0 zeros {zeros}, plane determinant', form.applyfunc(s.cancel).det(), determinant)


def reduce_squares(expression, squares):
    """Group the cleared numerator by parity in the named positive square roots."""
    numerator = s.fraction(s.cancel(expression))[0]
    roots = tuple(squares)
    remainder = 0
    for powers, coefficient in s.Poly(numerator, *roots).terms():
        remainder += coefficient*s.prod(root**(power%2)*squares[root]**(power//2)
                                        for root, power in zip(roots, powers))
    # The checks compare to zero; each denominator is a unit on the stated domain.
    return s.collect(s.expand(remainder), roots, func=s.factor)


def check_two_nonadjacent():
    # Use the five positive certificate edges as generators; their squares
    # have rational expressions in the three free parameters x,u,n.
    f, g, h, i, j = s.symbols('f g h i j', positive=True)
    A, B, D, X, m, n, p, q, r, v = s.symbols('A B D X m n p q r v', positive=True)
    W = f*g*h*i*j
    a, b, c, d, e = f*g, m*j*i, n*g*h, m*j*f, n*i*h
    M = s.Matrix([[0,0,a,b,0], [0,p,0,c,d], [a,0,0,0,e], [b,c,0,q,0], [0,d,e,0,r]])
    Y = cycle([W*(1-n)/(D*X), 0, W*(1-m)/D, 0, 0], [f,g,h,i,j])
    kap = e/a
    ell, nu = -d*kap/r, b*kap/r-c/d
    K = s.zeros(5)
    for row, col, value in [(0,1,kap), (0,4,ell), (1,3,nu), (1,4,1)]:
        K[row,col], K[col,row] = value, -value
    H, G = M*K-K*M, Y*K-K*Y
    x, u = s.symbols('x u', positive=True)
    p0, X0 = x+u, x+1
    A0, B0 = p0+1, p0+X0
    db = B0*u/(A0*B0+X0)
    da = x+db
    values = {A:A0, B:B0, D:B0+db, X:X0, m:(x+n*db)/da, p:p0,
              q:n*db, r:x+n*db, v:B0-1}
    squares = {f:A, g:B, h:1/n, i:D, j:X/m}

    def check(label, expression):
        eq('q2 nonadjacent '+label, reduce_squares(expression, squares).xreplace(values))

    for label, edge, square in [('a',a,A*B), ('b',b,m*X*D), ('c',c,n*B),
                                ('d',d,m*X*A), ('e',e,n*D)]:
        check('positive edge '+label, edge**2-square)
    comm = M*Y-Y*M
    for row in range(5):
        for col in range(row+1,5):
            check(f'[M,Y] {row}{col}', comm[row,col])
    check('nu', nu-2*c/(d*v))
    for row, col in [(0,0),(2,2),(1,2),(0,4),(3,4),(0,1),(2,3)]:
        check(f'projected H {row}{col}', H[row,col])
    table = [(1,1,-2*(c*nu+d),2*f*kap), (3,3,2*c*nu,0), (4,4,2*d,2*j*ell),
             (0,2,-e*ell,-g*kap), (0,3,-c*kap,f*nu-i*ell),
             (1,3,(p-q)*nu+b*kap,-i), (1,4,p-r,f*ell+j*kap-i*nu), (2,4,a*ell,g)]
    for row, col, hv, gv in table:
        check(f'H table {row}{col}', H[row,col]-hv)
        check(f'G table {row}{col}', G[row,col]-gv)
    check('G14 identity', G[1,4]/f-b*c/d**2+2*d*kap/r)


def check_two_adjacent():
    m, n, ell = s.symbols('m n ell', positive=True)
    x, y1, y2 = s.symbols('x y1 y2', positive=True)
    B0 = m+n-1
    E = ell-B0
    squares = {x:B0/(m*n), y1:(1-n)/(m*(m-ell)), y2:(1-m)/(n*(n-ell))}
    # Positive square roots give w=ell*y1*y2, u=x*n*y2 and v1=x*m*y1.
    w = ell*y1*y2
    d, e = E/(m-ell), E/(n-ell)
    b = s.Matrix([x*n*y2, x*m*y1])
    for label, edge, square in [
        ('w', w, ell**2*(1-m)*(1-n)/(m*n*(m-ell)*(n-ell))),
        ('u', b[0], B0*(1-m)/(m*(n-ell))),
        ('v1', b[1], B0*(1-n)/(n*(m-ell))),
    ]:
        eq('q2 adjacent positive edge '+label, reduce_squares(edge**2-square, squares))
    J = s.Matrix([[0,1],[-1,0]])
    S = s.Matrix([[0,1],[1,0]])
    C = s.Matrix([[d,w],[w,e]])
    detC = B0*(ell**2-2*m*n*ell+m*n*B0)/(m*n*(m-ell)*(n-ell))
    eq('q2 adjacent det C', reduce_squares(C.det()-detC, squares))
    y0 = s.Matrix([y1,y2])
    Y0 = s.Matrix([[(n-ell)*w/ell,1],[1,(m-ell)*w/ell]])
    # Check the two solved block equations with denominators cleared.
    for label, residual in [('y0', detC*y0+x*C*S*b), ('Y0', x*Y0-b*y0.T+x*S*C)]:
        for idx, value in enumerate(residual):
            eq(f'q2 adjacent {label} entry {idx}', reduce_squares(value, squares))
    M = s.BlockMatrix([[s.zeros(2),x*s.eye(2),b], [x*s.eye(2),C,s.zeros(2,1)],
                       [b.T,s.zeros(1,2),s.Matrix([[d+e]])]]).as_explicit()
    Y = s.BlockMatrix([[Y0,x*S,s.zeros(2,1)], [x*S,s.zeros(2),y0],
                       [s.zeros(1,2),y0.T,s.zeros(1)]]).as_explicit()
    comm = M*Y-Y*M
    for row in range(5):
        for col in range(row+1,5):
            eq(f'q2 adjacent [M,Y] {row}{col}', reduce_squares(comm[row,col], squares))


def check_missing_edges():
    z, D, T, r, v, x = s.symbols('z D T r v x', positive=True)
    M = s.diag(0,0,D-T*r/v,D,D-T*v/r)
    for i, weight in enumerate([x,x,r,T,v]):
        M[i-1,(i+1)%5] = M[(i+1)%5,i-1] = weight
    target = (z-D)*(z**2-D*z-2*x**2)*(z**2-(D-T*x**2/(r*v))*z-x**2)
    cp = M.charpoly()
    eq('q2 adjacent w1=w4=0 characteristic polynomial',
       reduce_squares(cp.as_expr().subs(cp.gen,z)-target, {x:r**2+v**2}))

    # At sigma=0 the squared edges are (A,B,ah,B,Aa/h), B=A+Aa/h.
    a, h, A = s.symbols('a h A', positive=True)
    B = A+A*a/h
    N = cycle([a,0,0,a-h,0], [s.sqrt(A),s.sqrt(B),s.sqrt(a*h),s.sqrt(B),s.sqrt(A*a/h)])
    cp = N.charpoly()
    eq('two nonadjacent sigma=0 characteristic polynomial', cp.as_expr().subs(cp.gen,z),
       (z-a)*(z**2+h*z-B)*(z**2-a*z-2*B))


check_H_pattern()
check_zero_diagonal_certificate()
check_two_nonadjacent()
check_two_adjacent()
check_missing_edges()

# 1. Original ten commutators and characteristic coefficients.
w=s.symbols('w0:5', positive=True); f=s.symbols('f0:5'); q=s.symbols('q0:5'); d=s.symbols('d0:5')
M=cycle(d,w);Y=s.diag(*q)
for i in range(5):Y[i,(i+2)%5]=Y[(i+2)%5,i]=f[i]/(w[i]*w[(i+1)%5])
Z=M*Y-Y*M; W=s.prod(w); A,B,C,D,E=[v*v for v in w]
for i in range(5):
    eq(f'ring flux {i}',w[i]*Z[i,(i+1)%5], f[(i-1)%5]-f[i]-w[i]**2*(q[i]-q[(i+1)%5]))
a,b=s.symbols('a b',positive=True)
zz=Z.subs(dict(zip(d,[a,0,0,b,0])))
expected=[a*f[0]*W-A*B*(C*f[3]-E*f[2]),b*f[1]*W-B*C*(A*f[3]-D*f[4]), B*f[4]-E*f[0],(b-a)*f[3]*W-D*E*(A*f[1]-C*f[0]),B*f[2]-D*f[1]]
# For each chord determine the monomial multiplier from the first nonzero coefficient.
for i,ex in enumerate(expected):
    raw=zz[i,(i+2)%5]; ratio=None
    for var in f:
        c=s.expand(raw).coeff(var);e=s.expand(ex).coeff(var)
        if c!=0 and e!=0:ratio=s.cancel(e/c);break
    if ratio is None:
        raise ValueError(f"No common chord coefficient at {i}")
    eq(f'nonadjacent chord {i}',raw*ratio,ex)

# Use squared edge variables in matching formulas, and P for the positive cycle product.
A,B,C,D,E=s.symbols('A B C D E',positive=True); P=s.symbols('P',positive=True)
X=s.Symbol('X');t=a+b; h=a-b
zvar=s.Symbol('z')
for label,diag,ec in [
 ('adjacent',[a,b,0,0,0],[1,-t,a*b-(A+B+C+D+E),t*(C+D)+a*B+b*E,A*C+A*D+B*D+B*E+C*E-a*b*(C+D),-a*B*D-b*C*E-2*P]),
 ('nonadjacent',[a,0,0,b,0],[1,-t,a*b-(A+B+C+D+E),b*(A+E)+a*(C+D)+t*B,A*C+A*D+B*D+B*E+C*E-a*b*B,-B*(a*D+b*E)-2*P])]:
    cp=cycle(diag,w).charpoly(zvar).all_coeffs()
    sub=dict(zip([A,B,C,D,E],[v*v for v in w]));sub[P]=W
    for i in range(6):eq(f'{label} coefficient {i}',cp[i],s.sympify(ec[i]).subs(sub))

# 2. The single-diagonal residual, preserving the endpoint f1=0.
l=s.Symbol('l',positive=True)
ff=[A,l*l-a*l,D*(l*l-a*l)/B,A,A*A/D]
# f4=A E/B=A^2/D, E=AB/D; C=l^2.
q1=(ff[0]-ff[4])/A;q4=(ff[3]-ff[4])/(A*B/D)
q2=q1+(ff[1]-ff[0])/B;q3=q2+(ff[2]-ff[1])/(l*l)
eq('single-diagonal final ring residual',ff[2]-ff[3]-D*(q3-q4),-D*a*(B-D)/(B*l))

# 3. The full seven-dimensional coordinate chart, not the j=0 restriction.
t,h,j,S,y,e2,V=s.symbols('t h j S y e2 V',real=True)
m=V/t-S-h*j/t;aa=(t+h)/2;bb=(t-h)/2
AA=aa*bb-e2-2*m-S;BB=m+j;EE=m-j;CC=(S-y)/2;DD=(S+y)/2
expr=AA*CC+AA*DD+BB*DD+BB*EE+CC*EE-aa*bb*(CC+DD)
e4=-e2*S-m*S-S*S+m*m-j*j+j*y
eq('adjacent full e4 chart',expr,e4)
eq('adjacent full e3 chart',t*(CC+DD)+aa*BB+bb*EE,V)
eq('adjacent transverse derivative',s.diff(e4,j).subs(j,0),y-h*(2*(V/t-S)-S)/t)
eq('adjacent S derivative',s.diff(e4,S).subs(j,0),2*S-e2-3*V/t)
eq('adjacent y derivative of e4',s.diff(e4,y).subs(j,0))
eq('adjacent h derivative of e4',s.diff(e4,h).subs(j,0))
edge, common = s.symbols('A B', positive=True)
# At j=0, sqrt(CD)=sqrt(S^2-y^2)/2 and the common edge square is B=E.
e5_slice = common*(aa*(S+y)/2 + bb*(S-y)/2 + s.sqrt(edge)*s.sqrt(S**2-y**2))
eq('adjacent y derivative of e5', s.diff(e5_slice,y),
   common*(h/2-s.sqrt(edge)*y/s.sqrt(S**2-y**2)))
C0,ell,k0=s.symbols('C0 ell k0');pol=(C0-h*h/4)*(S*S-k0*k0*h*h)-(ell-k0*h*h/2)**2
eq('adjacent escape curve constant',s.expand(pol).coeff(h,0),C0*S*S-ell*ell)

# 4. Forward C chart and all guard-relevant identities.
b,h,k,L,B=s.symbols('b h k L B',positive=True);a=b+h;t=a+b;p=a*b;N=L*(L-h);R=k*(k+h);j=L-h/2;c=k+h/2;z=h*h;nu=L+b
A=b*(k+L)*(L-h)/k;C=a*(k+L)*L/(k+h);D=B-N*(b-k)/(k+h);E=B-N*(b-k)/k
delta_D, delta_E = B-D, B-E
X=delta_D*delta_E;g=(B+N)*(B*N+X);Jc=g+2*B*(X-N*N)
eq('C flow sum left',A+E,B+(L-h)*(L+b));eq('C flow sum right',C+D,B+L*(L+b))
eq('C product residual',D*E*R-B*p*N,(B*B+X+2*B*N)*R-B*N*(t*k+b*(b+2*h)))
eq('C second elimination equation',t*k,b*b-(X-N*N)*R/(N*N))
eq('C E guard equivalence before elimination',R*(E-a*N/(k+h)),(B+N)*R-N*(t*c-z/2))
eq('C weak endpoint E guard', (E-a*N/(k+h)).subs(B,N),N*(k-b)*(2*k+h)/(k*(k+h)))
e2=p-A-B-C-D-E;e3=-b*(A+E)-a*(C+D)-t*B;e4=(A+E)*(C+D)-X-p*B+B*B
P=B*p*(k+L)*N/R;e5=B*(a*D+b*E)+2*P
eq('C center e2',e2,p-3*B-2*j*nu)
eq('C center e3',4*t*j*nu-2*t**3+8*t*e2-12*e3,(6*j+t)*z)
eq('C center e4',e4,(B+j*nu)**2-z*nu*nu/4-p*B+B*B-X)
eq('C center e5 pre-elimination',(e5-B*t*(B+N))*R,B*N*(2*p*L-b*b*h-h*h*k))
eq('C cycle product formula from matching',A*C,p*(k+L)**2*N/R)
B,N,X,t,z=s.symbols('B N X t z',positive=True);p=(t*t-z)/4;g=(B+N)*(B*N+X);Jc=g+2*B*(X-N*N);c=t/2-p*Jc/(t*g);R0=2*B*N*N*p/g;Kc=p*Jc**2-2*B*X*t*t*g
# These do not assume Kc=0 until explicitly used in the proof.
eq('C reconstruction K identity',c*c-z/4-R0,p*Kc/(t*t*g*g))
eq('C reconstruction E margin',(B+N)*R0-N*(t*c-z/2),N*p*(B-N)/(B+N))
eq('C reconstruction product bracket',2*N*(B*B+2*B*N+X)+Jc-3*g)
eq('C positive Jc',Jc,B*N*(B-N)+(3*B+N)*X)

# 4b. Nondegenerate q2 second-order trace form in the exact quotient ring.
x,d,e,w,u,v,kap=s.symbols('x d e w u v kap', nonzero=True)
C=s.Matrix([[d,w],[w,e]]);b=s.Matrix([u,v]);h=d+e;D=d*e-w*w
J=s.Matrix([[0,1],[-1,0]]);S=s.Matrix([[0,1],[1,0]])
M=s.BlockMatrix([[s.zeros(2),x*s.eye(2),b],[x*s.eye(2),C,s.zeros(2,1)],[b.T,s.zeros(1,2),s.Matrix([[h]])]]).as_explicit()
cp=-x*C*S*b/D;Dp=(b*cp.T-x*S*C)/x
Y=s.BlockMatrix([[Dp,x*S,s.zeros(2,1)],[x*S,s.zeros(2),cp],[s.zeros(1,2),cp.T,s.zeros(1)]]).as_explicit()
q=-C*J*b/D;T=J*C+b*q.T;al=-T[0,1]/x
K0=s.diag(J,J,0);K1=s.BlockMatrix([[al*J,J,s.zeros(2,1)],[J,s.zeros(2),q],[s.zeros(1,2),-q.T,s.zeros(1)]]).as_explicit()
cm=lambda A,K:A*K-K*A
G=s.groebner([u*u+D-kap*d,v*v+D-kap*e],u,v,d,e,w,kap,x)
for row, col in [(0,0),(0,1),(1,1),(0,3),(1,2),(2,4),(3,4)]:
    entry = cm(M,K1)[row,col]
    eq(f'q2 adjacent projected [M,K1] {row}{col}', G.reduce(s.fraction(s.cancel(entry))[0])[1])
eq('q2 adjacent T1 off-diagonal sum', G.reduce(s.fraction(s.cancel(T[0,1]+T[1,0]))[0])[1])
for name,expr in [('B00',s.trace(cm(M,K0)*cm(Y,K0))),('B01',s.trace(cm(M,K0)*cm(Y,K1))-4*x*h*(kap*w-u*v)/D),('B10',s.trace(cm(M,K1)*cm(Y,K0))-4*x*h*(kap*w-u*v)/D)]:
    num=s.fraction(s.cancel(expr))[0]
    eq('q2 trace form '+name,G.reduce(num)[1])

# 5. The two gamma-zero conjugations in Section 5.4, in odd/even block order.
x,h,w0=s.symbols('x h w0',positive=True);z=s.Symbol('z')
A2=s.Matrix([[0,x],[x,h-x]])
A3=s.Matrix([[x,x,0],[x,0,w0],[0,w0,h]])
# In the reordered M, b=w0*(c,s) and C has eigenvalues x,h-x along
# (c,s) and its perpendicular. Reduce only by c^2+s^2=1.
cosine, sine = s.symbols('c s', real=True)
direction = s.Matrix([cosine, sine])
C_gamma = (h-x)*s.eye(2) + (2*x-h)*direction*direction.T
M_gamma = s.zeros(5)
M_gamma[:2, 2:4] = M_gamma[2:4, :2] = x*s.eye(2)
M_gamma[2:4, 2:4] = C_gamma
M_gamma[:2, 4] = w0*direction
M_gamma[4, :2] = w0*direction.T
M_gamma[4, 4] = h
Q_orth = s.Matrix([
    [-sine,  0,      0,      cosine, 0],
    [cosine, 0,      0,      sine,   0],
    [0,     -sine,   cosine, 0,      0],
    [0,      cosine, sine,   0,      0],
    [0,      0,      0,      0,      1],
])
for label, residual in [('orthogonality', Q_orth.T*Q_orth-s.eye(5)),
                        ('odd/even blocks', Q_orth.T*M_gamma*Q_orth-s.diag(A2,A3))]:
    for index, entry in enumerate(residual):
        eq(f'gamma-zero M {label} {index}', s.rem(entry, cosine**2+sine**2-1, sine))
cp=s.expand(A2.charpoly(z).as_expr()*A3.charpoly(z).as_expr()).subs(w0**2,x*(2*x-h))
eq('q2 degenerate block factorization',cp,(z-2*x)*(z*z+(x-h)*z-x*x)**2)
be=s.Symbol('beta',positive=True);Rmat=cycle([h/2,0,h,0,h/2],[x,be,be,x,x-h/2]);rcp=Rmat.charpoly(z).as_expr()
eq('q2 explicit reflection factorization',rcp.subs(be**2,x*(2*x-h)/2),(z-2*x)*(z*z+(x-h)*z-x*x)**2)
# Verify the actual even/odd reflection basis rather than only the spectrum.
E1=s.Matrix([1,0,0,0,1])/s.sqrt(2);E2=s.Matrix([0,1,0,1,0])/s.sqrt(2);E3=s.Matrix([0,0,1,0,0]);O1=s.Matrix([1,0,0,0,-1])/s.sqrt(2);O2=s.Matrix([0,1,0,-1,0])/s.sqrt(2);U=s.Matrix.hstack(O2,O1,E1,E2,E3)
for i,val in enumerate(U.T*U-s.eye(5)):eq(f'q2 reflection orthogonal basis {i}',val)
for i,val in enumerate(U.T*Rmat*U-s.diag(A2,A3.subs(w0,s.sqrt(2)*be))):eq(f'q2 reflection block entry {i}',val)

# 6. R reflection coefficient identities, with trace relation enforced.
r,e,d,mu,q,rho,beta,tau=s.symbols('r e d mu q rho beta tau');k=rho+mu+beta-q-tau;d0=q-mu
w0=2*r-e+d0;hh=tau-2*r;xx=(mu-e)*(q+e);Ar=2*(r+d0);Y=k*(rho+beta)-rho*beta-mu*q+tau*d0+2*(tau-d0)*r-4*r*r
Br=Y+Ar*(tau-4*r-d0);Cr=-(2*r+d0)*Y-hh*mu*q+rho*beta*k
F=Ar*e*e+Br*e+Cr
YY=Y+Ar*e
# Trace of even block is rho+beta-k.
eq('R even trace',w0+e+hh,rho+beta-k)
eq('R even second coefficient',w0*e+(w0+e)*hh-xx-YY,rho*beta-k*(rho+beta))
eq('R even determinant residual',w0*e*hh-w0*YY-xx*hh+rho*beta*k,F)
eq('R left endpoint value',F.subs(e,-Y/Ar),(hh-rho)*(hh-beta)*(hh+k))

# Section 9. Work in sparse polynomial rings over QQ, including on Q=0.
def projection_data(j, t, e2, e3, e4, e5):
    D0 = 6*j+t
    G0 = 4*D0
    nu = j+t/2
    Zn = 4*t*j*nu-2*t**3+8*t*e2-12*e3
    pn = t**2*D0-Zn
    Nn = 4*j**2*D0-Zn
    Bn = (pn-G0*e2-2*G0*j*nu)/3
    Xn = (Bn+G0*j*nu)**2-Zn*G0*nu**2-pn*Bn+Bn**2-e4*G0**2
    dn = (Bn+Nn)*(Bn*Nn+Xn)
    Jn = dn+2*Bn*(Xn-Nn**2)
    Hn = t*Nn*(e5*G0**2-Bn*t*(Bn+Nn))*G0-4*Bn*Zn*(Xn-Nn**2)-dn*(t*j*G0+2*Zn)
    Kn = pn*Jn**2-2*Bn*Xn*t**2*dn*G0
    return Zn, pn, Nn, Bn, Xn, dn, Jn, Hn, Kn


def check_projection():
    R, j, t, e2, e3, e4, e5 = s.ring('j,t,e2,e3,e4,e5', s.QQ)
    Zn, pn, Nn, Bn, Xn, dn, Jn, Hn, Kn = projection_data(j,t,e2,e3,e4,e5)
    D0, G0 = 6*j+t, 4*(6*j+t)
    eq('projection trace identity H_n + 2 Z_n J_n',
       (Hn+2*Zn*Jn-t*G0*(Nn*(e5*G0**2-Bn*t*(Bn+Nn))-j*dn)).as_expr())
    eq('projection trace identity K_n + Z_n J_n^2',
       (Kn+Zn*Jn**2-t**2*(D0*Jn**2-2*Bn*Xn*dn*G0)).as_expr())
    for name, poly, degree, weight, leading in [
        ('H_n', Hn, 11, 12, -49152*t), ('K_n', Kn, 20, 21, -235929600*t)
    ]:
        eq(name+' degree in j', poly.degree(j), degree)
        eq(name+' leading coefficient in j', (poly.coeff_wrt(j,degree)-leading).as_expr())
        weights = (1,1,2,3,4,5)
        if any(sum(i*w for i,w in zip(powers,weights)) != weight for powers in poly):
            raise ValueError(name+' fails weighted homogeneity')
    eq('first subresultant minor degree budget', 10*21+19*12+sum(range(10))
       +sum(range(19))-sum(range(2,30)), 220)
    # Extract constant coefficients successively, preserving the universal ring.
    for name, value, target in [('Z_n',Zn,-12*e3), ('N_n',Nn,12*e3),
                                ('B_n',Bn,4*e3), ('X_n',Xn,-16*e3**2),
                                ('d_n',dn,512*e3**3), ('J_n',Jn,-768*e3**3),
                                ('H_n',Hn,-18432*e3**4)]:
        eq(name+' at j=t=0', (value.coeff_wrt(j,0).coeff_wrt(t,0)-target).as_expr())

    R, D0, Q, t, e2, e4, e5 = s.ring('D0,Q,t,e2,e4,e5', s.QQ)
    j = (D0-t)/6
    e3 = -(Q+20*t**3/9-8*t*e2)/12
    Zn, pn, Nn, Bn, Xn, dn, Jn, Hn, Kn = projection_data(j,t,e2,e3,e4,e5)
    b1 = 4*t**2/9-4*e2/3
    x2 = 2*b1**2-4*t**2*b1/3-16*e4
    for name, value, target in [
        ('Z_n', Zn, Q+t*D0*(D0+t)/9), ('p_n', pn, -Q+8*t**2*D0/9-t*D0**2/9),
        ('N_n', Nn, -Q+D0**2*(D0-3*t)/9),
        ('B_n', Bn, -Q/3+b1*D0-t*D0**2/9-2*D0**3/27),
    ]:
        eq(name+' expansion at Q=delta', (value-target).as_expr())
    for name, poly, order, target in [
        ('B_n',Bn,1,b1), ('X_n',Xn,2,x2), ('d_n',dn,3,b1*x2), ('J_n',Jn,3,3*b1*x2),
        ('H_n',Hn,4,R.zero), ('K_n',Kn,7,R.zero)
    ]:
        if any(powers[0]+powers[1] < order for powers in poly):
            raise ValueError(f'{name} has a term below total (D0,Q)-order {order}')
        pure = poly.coeff_wrt(Q,0).coeff_wrt(D0,order)
        eq(f'{name} pure D0^{order} coefficient modulo Q', (pure-target).as_expr())

    x, u, tau, e2, e3, e4, e5 = s.symbols('x u tau e2 e3 e4 e5')
    original = s.Poly(x**5-tau*x**4+e2*x**3-e3*x**2+e4*x-e5, x)
    shifted = s.Poly(original.as_expr().subs(x,x+u),x)
    t, e2u, e3u = -shifted.nth(4), shifted.nth(3), -shifted.nth(2)
    delta0 = -20*tau**3/9+8*tau*e2-12*e3
    eq('delta(u) shift expansion', -20*t**3/9+8*t*e2u-12*e3u,
       delta0+4*(tau**2/3-e2)*u+4*tau*u**2/3-20*u**3/9)


check_projection()

# Leading resultant coefficient from the 31-by-31 Sylvester matrix over GF(7).
j = s.Symbol('j')
H, K = projection_data(j, *map(s.Integer, (-5,10,-10,5,-1)))[-2:]
hp=s.Poly(H,j,domain=s.QQ);kp=s.Poly(K,j,domain=s.QQ)
def mod(q):return int(q.p)%7*pow(int(q.q)%7,-1,7)%7
ha=[mod(v) for v in hp.all_coeffs()];ka=[mod(v) for v in kp.all_coeffs()]
if not (ha[::-1]==[0,5,0,2,6,2,3,2,2,1,2,4] and ka[::-1]==[3,3,4,5,0,6,2,6,5,3,2,3,2,2,2,0,3,0,0,4,6]):
    raise ValueError("Unexpected ascending coefficient arrays modulo 7")
size=hp.degree()+kp.degree();mat=[]
for p,n in [(ha,kp.degree()),(ka,hp.degree())]:
    for i in range(n):mat.append([0]*i+p+[0]*(size-i-len(p)))
det=1
for i in range(size):
    row=next(k for k in range(i,size) if mat[k][i]%7)
    if row!=i:mat[i],mat[row]=mat[row],mat[i];det=-det
    piv=mat[i][i]%7;det=det*piv%7
    for k in range(i+1,size):
        mult=mat[k][i]*pow(piv,-1,7)%7
        for a in range(i,size):mat[k][a]=(mat[k][a]-mult*mat[i][a])%7
eq('mod-7 31x31 resultant determinant',s.Integer(det%7),s.Integer(3))

print(f'ALL {N_CHECKS} EXACT IDENTITY CHECKS PASS')
