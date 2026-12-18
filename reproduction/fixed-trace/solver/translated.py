from sympy import symbols,Poly,expand,factor
x,a,b,c,d,e,h,z = symbols('x a b c d e h z')
D=d+a*x; Z=c+b*x+2*a**2*x**2
n=z-z**2+x
Y=(3*D+x)*Z-2*(D+x)*D*x
F=n*Y**2-2*(D+x)*D*Z*(Z-D*x)
G=(e+h*x)*x-4*D*n*(D+x)*x-(D+(D+x)*z-2*n*(3*D+x))*Z
def cof(f,i):return Poly(f,x).nth(i)
M=sum((4*cof(Y,i)-cof(G,i+1))*x**i for i in (1,2,3))
M=expand(M+(z-z**2)*sum(cof(M,i)*x**(i-1) for i in (2,3)))
if not __debug__: raise RuntimeError('enable assertions')
def iszero(f): return expand(f)==0
J=4*F-M*G
P=c*d
assert iszero(cof(F,0)+(3*z-2)*(3*z-1)*P**2)
assert iszero(cof(G,0)+(2*z-1)*(3*z-1)*P)
assert Poly(cof(F,1),c,d).rem(Poly(P,c,d)).is_zero
assert iszero(cof(F,7)-4*a**2*(3*a**2-1)**2)
assert Poly(cof(F,6)+4*(1+a)*a**4*(2*a-1),a).rem(Poly(3*a**2-1,a)).is_zero
assert iszero(cof(G,4)-4*a*(3*a**2-1))
assert Poly(J,x).degree()==6
for i in (4,5,6):
 assert Poly(cof(J,i),a).rem(Poly(a**(i-3),a)).is_zero
print('translated low and high coefficients, exceptional sixth coefficient OK')
