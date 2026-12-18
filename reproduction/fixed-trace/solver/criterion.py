"""Exact decision procedure for the symmetric nonnegative inverse eigenvalue
problem of order five. Branch labels retain the original numbering. See Sections 6 and 7 of the paper.

Use rational inputs, e.g. python criterion.py 100 35 34 -72 -72
Strings containing decimals and fractions are also read exactly.
Requires SymPy. No floating-point tolerance is used.
"""
import sys, json
from contextvars import ContextVar
_trace=ContextVar("trace",default=None)
def record(**data):
    log=_trace.get()
    if log is not None: log.append(data)


import sympy as sp
from sympy import QQ
from sympy.polys.rings import ring
from sympy.polys.agca.extensions import MonogenicFiniteExtension

Z = sp.Symbol("z")
HALF = sp.Rational(1, 2)


def reflection(r, a, b, c, d):
    """Test (14). All three inequalities follow from the equality in this range."""
    R = sp.Symbol("R")
    for f, j in ((1, 0), (0, HALF)):
        for s, other in ((r+a-R, b), (b, r+a-R)):
            for t, neg in ((c, d), (d, c)):
                v = t-s+j
                y2 = (s-j)*(t+j)
                twice_x2 = f*(j+v)+j*v-y2-R*other+(R+other)*neg
                eq = sp.Poly(f*(j*v-y2)-v*twice_x2+R*other*neg, R, domain=QQ)
                # v,y2>0. At a root v*twice_x2=R*other*neg-f*s*t>0,
                # since R>=t, neg>s, other>1.
                if eq.degree()!=2 or eq.LC()!=-(r+a if s!=b else r+a-1+j):
                    raise ArithmeticError("reflection leading term")
                roots=eq.intervals(inf=d,sup=r,eps=sp.Rational(1,10**12))
                record(test="reflection",f=f,j=j,s=str(s),t=t,coeff=eq.all_coeffs(),roots=roots)
                if roots: return True
    return False


def polynomials(r, a, b, c, d):
    """Return F,G, then the strict and weak inequality polynomials for H."""
    _, H, z = ring("H,z", QQ)
    r, a, b, c, d = map(QQ.convert, (r, a, b, c, d))
    U = r+a
    V, Q, C0 = U-1, c*d-b*(c+d), b*c*d
    K, J = U*V-Q-H, H*V-U*Q-C0
    L, N = H*Q+U*C0, H*C0
    s = 6*z-2
    D = -4*z**3+3*z**2+2*K*z-J
    n = -z**2+2*z+2*K-3*J
    B = s*(z*z-z)+n
    W = (D+B)/2
    X = 2*W*(2*D+s*z*z)-2*n*D-L*s*s
    Y = (W+D)*X-2*W*D*B
    F = n*Y**2-s*W*D*X*(X-D*B)
    G = N*s**3*B-8*D*n*W*B-(D*s+2*W*z*s-4*n*(W+D))*X
    return F, G, [D, B, X, n, D*X-Y], [s-4*n, Y, H-r*a, d*(U-d)-H]


class RealEmbedding:
    """Sign in QQ[z]/(m), m irreducible. An isolating interval chooses the root."""
    def __init__(self, m, interval):
        self.m = m
        self.left, self.right = interval

    def sign(self, elem):
        cs = elem.rep.to_list()
        if not cs:
            return 0
        while True:
            a, b = QQ.convert(self.left), QQ.convert(self.right)
            lo = hi = cs[0]
            for c in cs[1:]:
                corners = lo*a, lo*b, hi*a, hi*b
                lo, hi = min(corners)+c, max(corners)+c
            if lo > 0:
                return 1
            if hi < 0:
                return -1
            # The representative is reduced modulo m, hence is either zero
            # identically or is nonzero at every root of m.
            if a == b:
                return 0
            width = self.right - self.left
            self.left, self.right = self.m.refine_root(
                self.left, self.right, eps=min(width/4, width**2))


def field_gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def signed_remainders(P, Q):
    """Sturm chain for the Tarski query with weight Q at the roots of P."""
    seq = [P]
    B = (P.diff(P.ring.gens[0])*Q) % P
    while B:
        seq.append(B)
        B = -(seq[-2] % B)
    return seq


def variations(seq, x, sign):
    signs = [sign(f(x)) for f in seq]
    nz = [s for s in signs if s]
    return sum(a != b for a, b in zip(nz, nz[1:]))


def sign_test(P, strict, weak, low, high, sign):
    """Does a real root of P in [low,high] pass all sign tests?

    P is a univariate polynomial over an exactly ordered algebraic field.
    For P identically zero we sample the bounded sign cells by Rolle's theorem.
    """
    R = P.ring
    x = R.gens[0]
    if any(not q for q in strict):
        return False
    if not P:
        B = (x-low)*(x-high)
        for q in strict+weak:
            if q.degree() > 0:
                B = B*q
        P = B*B.diff(x)
    if P.degree() < 1:
        return False

    def accepts(v):
        return (all(sign(q(v)) > 0 for q in strict)
                and all(sign(q(v)) >= 0 for q in weak))

    if P.degree() == 1:
        # The weak tests already include both interval endpoints.
        a, b = -P.get((0,), R.domain.zero), P.LC
        # Test q(a/b) by homogeneous evaluation, without any inversion.
        def eval_sign(q):
            if not q:
                return 0
            coefs = q.to_dense()
            y = coefs[0]
            pow_b = R.domain.one
            for c in coefs[1:]:
                pow_b *= b
                y = y*a + c*pow_b
            return sign(y) * (sign(b) if q.degree() % 2 else 1)
        return (all(eval_sign(q) > 0 for q in strict)
                and all(eval_sign(q) >= 0 for q in weak))
    P = P.exquo(field_gcd(P, P.diff(x)))
    for end in (low, high):
        if not P(end):
            if accepts(end):
                return True
            P = P.exquo(x-end)
    if low == high or P.degree() < 1:
        return False

    # At an isolated simple root alpha the difference of variations for
    # P, (P' Q) mod P, ... equals sign Q(alpha), including when Q(alpha)=0.
    count_chain = signed_remainders(P, R.one)
    chains = [(signed_remainders(P, q), 1) for q in strict]
    chains += [(signed_remainders(P, q), 0) for q in weak]

    def count(a, b):
        return variations(count_chain, a, sign)-variations(count_chain, b, sign)

    pending = [(low, high, count(low, high))]
    while pending:
        left, right, nr = pending.pop()
        if nr == 1:
            if all(variations(ch, left, sign)-variations(ch, right, sign) >= minimum
                   for ch, minimum in chains):
                return True
        elif nr > 1:
            mid = (left+right)/2
            while not P(mid):
                mid = (left+mid)/2
            nleft = count(left, mid)
            pending.extend(((left, mid, nleft), (mid, right, nr-nleft)))
    return False


def interval_mul(a, b):
    vals = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return min(vals), max(vals)


def interval_eval(coeffs, x):
    lo = hi = QQ.zero
    for c in coeffs:
        lo, hi = interval_mul((lo, hi), x)
        lo, hi = lo+c, hi+c
    return lo, hi


def from_coeffs(cs):
    return sp.Poly.from_list(cs or [0], Z, domain=QQ)


def fast_linear(m, intervals, linear, strict, weak):
    # The common root can be evaluated by -B(z)/A(z). Work with enclosures
    # of the original polynomials, avoiding coefficient swell in QQ[z]/(m).
    record(test="linear",factor=m.all_coeffs(),intervals=intervals)
    A, B = linear.to_dense()
    tests = [(q.to_dense(), True) for q in strict]+[(q.to_dense(), False) for q in weak]
    for (lo, hi), _ in intervals:
        if hi <= HALF:
            continue
        tests_left = tests
        for digits in (12, 28, 60, 128, 256):
            if lo != hi:
                lo, hi = m.refine_root(lo, hi, eps=sp.Rational(1, 10**digits))
            x = (QQ.convert(lo), QQ.convert(hi))
            if lo <= HALF:
                continue
            al, ah = interval_eval(A, x)
            if al <= 0 <= ah:
                continue
            bl, bh = interval_eval(B, x)
            y = interval_mul((-bh, -bl), (1/ah, 1/al))
            undecided = []
            for cs, strict_flag in tests_left:
                val = (QQ.zero, QQ.zero)
                for row in cs:
                    vl, vh = interval_mul(val, y)
                    cl, ch = interval_eval(row, x)
                    val = vl+cl, vh+ch
                if val[1] < 0 or (val[1] == 0 and strict_flag):
                    break
                if val[0] < 0 or (val[0] == 0 and strict_flag):
                    undecided.append((cs, strict_flag))
            else:
                if not undecided:
                    record(test="linear-pass",z=[lo,hi],H=y)
                    return True
                tests_left = undecided
                continue
            record(test="linear-reject",z=[lo,hi],H=y,upper=val[1],strict=strict_flag,
                   guard=tests.index((cs,strict_flag)))
            break
        else:
            return None   # Exact field calculation for equality or close calls
    return False


def integer_subresultants(F, G):
    # Clear scalar denominators before polynomial subresultant divisions.
    base = F.ring.clone(domain=sp.ZZ)
    def primitive(P):
        return P.clear_denoms()[1].set_ring(base).primitive()[1]
    f, g = primitive(F), primitive(G)
    subs = f.subresultants(g)
    # A defective sequence may skip degree one. In this case compute the
    # resultant separately instead of identifying it with the final scalar.
    if subs[-2].degree() != 1:
        subs[-1] = base.from_dict({(0, i): c for (i,), c in f.resultant(g).items()})
    return [h.set_ring(F.ring) for h in subs]


def reduce_projection(raw, r,a,b,c,d):
    """Remove the universal factors before taking a square-free part."""
    z=Z
    U=r+a
    Q,C=c*d-b*(c+d),b*c*d
    A,h,s=2*z+U-1,3*U-1,6*z-2
    n=z-z*z
    H=(-z*z+2*z+2*U*(U-1)+(3*U-2)*Q+3*C-s*n)/h
    D=(U*(U-1)-Q-H-2*z*z+z+n)/3
    X=D*(2*D+z*z)-2*n*D-(U*C+Q*H)
    poly=lambda t:sp.Poly(t,z,domain=QQ)
    mid=raw.exquo(poly(s)**28)
    div=(poly(D)*poly(X))**2*poly(3*z-1)*poly(A)**4*poly(3*A*A-h*h)
    out=mid.exquo(div)
    if (mid.degree(),out.degree())!=(70,45): raise ArithmeticError("degree")
    return out.monic()


def nonreflection(r, a, b, c, d):
    F, G, strict, weak = polynomials(r, a, b, c, d)
    subs = integer_subresultants(F, G)
    resultant = sp.Poly(subs[-1].as_expr(), Z, domain=QQ)
    linear = next((f for f in subs if f.degree() == 1), None)
    if resultant.degree() != 98:
        raise ArithmeticError("unexpected resultant degree")
    low, high = r*a, d*(r+a-d)
    reduced=reduce_projection(resultant,r,a,b,c,d)
    record(test="projection", degrees=[98,70,45], monic=reduced.all_coeffs(),
           relation=[list(map(str,row)) for row in linear.to_dense()] if linear is not None else None)
    m = reduced.sqf_part()
    if linear is not None:
        bad = m.gcd(from_coeffs(F.to_dense()[0]) * from_coeffs(G.to_dense()[0])
                    * from_coeffs(linear.to_dense()[0]))
        good = m.exquo(bad)
        if good.degree() > 0:
            ints = good.intervals(inf=HALF, eps=sp.Rational(1, 10**8))
            solved = fast_linear(good, ints, linear, strict, weak)
            if solved is True:
                return True
            if solved is False:
                m = bad
    factors = m.factor_list()[1]
    for m, _ in factors:
        intervals = m.intervals(inf=HALF, eps=sp.Rational(1, 10**8))
        if not intervals:
            continue
        if linear is not None and all(
                from_coeffs(P.to_dense()[0]).rem(m) for P in (F, G, linear)):
            solved = fast_linear(m, intervals, linear, strict, weak)
            if solved is not None:
                if solved:
                    return True
                continue
        E = MonogenicFiniteExtension(m.monic())
        # m is irreducible. Divide in QQ[z]/(m), without requiring
        # divisibility of the polynomial representatives in QQ[z].
        E.quo = E.exquo = lambda f, g: f/g
        R, _ = ring("H", E)

        def specialize(f):
            return R.from_list([E(sp.Poly.from_list(cs or [0], Z, domain=QQ).rep)
                                for cs in f.to_dense()])

        p, q = specialize(F), specialize(G)
        # A nonzero first subresultant is a linear relation at a common
        # root. When both leading coefficients survive specialization,
        # the resultant being zero guarantees a common root.
        relation = specialize(linear) if linear is not None else R.zero
        if p.degree() == 7 and q.degree() == 4 and relation.degree() == 1:
            P = relation
        elif not p:
            P = q
        elif not q:
            P = p
        else:
            P = field_gcd(p, q)
        if P and P.degree() < 1:
            continue
        pos = list(map(specialize, strict))
        nonneg = list(map(specialize, weak))
        for interval, _ in intervals:
            field = RealEmbedding(m, interval)
            if field.sign(E.generator-E(HALF)) <= 0:
                continue
            passed=sign_test(P, pos, nonneg, low, high, field.sign)
            record(test="field",factor=m.all_coeffs(),z=interval,P=str(P),passed=passed)
            if passed:
                return True
    return False


def decision(values):
    """Return the Boolean answer and the step that settled it."""
    vals = list(values)
    if len(vals) != 5:
        raise ValueError("five rational numbers required")
    if any(isinstance(x, (float, sp.Float)) for x in vals):
        raise TypeError("use integers, rationals or strings for exact input")
    vals = sorted(map(sp.Rational, vals), reverse=True)
    r, a, b, fourth, fifth = vals
    c, d = -fourth, -fifth
    S = sum(vals)
    record(test="outer",trace=S,perron=r-d,mn=S-a+d,outer=S-b)
    if r < d or S < 0 or a-d > S:
        return False, "(1)"
    if b <= S:
        return True, "(1)"
    R0 = r-S
    record(test="zero",gap=R0-d,cubic=R0**3+a**3+b**3-c**3-d**3)
    if R0 >= d and R0**3+a**3+b**3 >= c**3+d**3:
        return True, "trace zero + Perron increase"
    if S == 0:
        return False, "trace zero"
    args = tuple(x/S for x in (r, a, b, c, d))
    if reflection(*args):
        return True, "(14)"
    return nonreflection(*args), "(19)"


def realizable(values):
    return decision(values)[0]


def certificate(values):
    values=list(values)
    log=[]
    token=_trace.set(log)
    try:
        ok,label=decision(values)
    finally:
        _trace.reset(token)
    return json.loads(json.dumps(dict(values=list(map(str,map(sp.Rational,values))),
        status="SAT" if ok else "UNSAT",branch=label,trace=log),default=str))


if __name__ == "__main__":
    print(json.dumps(certificate(sys.argv[1:]),indent=2))
