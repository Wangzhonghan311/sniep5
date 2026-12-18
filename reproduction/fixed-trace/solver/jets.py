"""Check a replacement of the implicit-function step at A=0."""
import sympy as s
m,a,D,Z,z,H,B=s.symbols('m a D Z z H B')
b=1+m*B
w=(D+b)/2
y=(w+D)*Z-2*w*D*b
g=H*b*m*m-8*D*w*b-(m*D+2*m*w*z-4*(w+D))*Z
f=y**2-m*w*D*Z*(Z-D*b)
def order(P):
    return min(sum(k) for k,v in s.Poly(P,D,Z,m).terms() if v)
assert order(g-4*y)==2 and order(f)==2
assert order(f-g*(y/2-g/16))==4
assert order(f-g*(y/2-g/15))==2
print('fourth-order replacement verified, wrong divisor rejected')
# Lower bound for every initial-column minor after the four f row operations.
import itertools
for rows in itertools.permutations(range(11),4):
    shifts=[i if i<4 else i-4 for i in rows]
    if any(sh>j for j,sh in enumerate(shifts)): continue
    assert sum(max(0,(4 if i<4 else 1)+sh-j) for j,(i,sh) in enumerate(zip(rows,shifts)))>=4
print('all nontrivial 4-column Leibniz terms have order at least four')
p,q,t=s.symbols('p q t')
gap=(p+q+t)*(p+q)/q+t-q
assert s.cancel(gap-2*p-p*p/q-t*(2+p/q))==0
assert s.cancel(gap-p-p*p/q-t*(2+p/q))==p
print('corrected lower bound verified, previous equality differs by p')
