"""Independent lifting of the 45-degree quotient on two simple test fibers.
No use of criterion.decision for candidate selection. Fails closed on ties."""
from quotient import *
import raw98
class I:
    def __init__(self,l,h=None):
        self.l=s.Rational(l);self.h=s.Rational(h) if h is not None else self.l
    def __add__(self,a):
        if not isinstance(a,I):a=I(a)
        return I(self.l+a.l,self.h+a.h)
    __radd__=__add__
    def __neg__(self):return I(-self.h,-self.l)
    def __sub__(self,a):return self+(-a)
    def __rsub__(self,a):return -self+a
    def __mul__(self,a):
        if not isinstance(a,I):a=I(a)
        v=[x*y for x in [self.l,self.h] for y in [a.l,a.h]]
        return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,a):
        if not isinstance(a,I):a=I(a)
        assert a.l*a.h>0
        return self*I(1/a.h,1/a.l)
    def sign(self):
        if self.l>0:return 1
        if self.h<0:return -1
        if self.h==self.l==0:return 0
        raise ArithmeticError('ambiguous interval')
def horner(cs,at):
    w=I(0)
    for coef in cs:w=w*at+coef
    return w
def check(U0,j,c,e,inputs,total):
    Q0=c*e-j*(c+e);C0=j*c*e
    args={U:U0,Q:Q0,C:C0}
    def poly(v):return s.Poly(v.subs(args),n,z,domain=s.QQ)
    def un(v):return s.Poly(v,z,domain=s.QQ)
    ff,gg=poly(F),poly(G)
    R=un(ff.resultant(gg).as_expr())
    divisor=un(((3*z-1)*A**4*(3*A**2-b*b)*(d0*t0)**2).subs(args))
    proj=R.exquo(divisor).monic()
    assert proj.degree()==45
    if proj.sqf_part().degree()!=45:raise ArithmeticError('multiple projection roots')
    lin=next(v for v in ff.subresultants(gg) if v.degree()==1)
    u=un(lin.as_expr().coeff(n));v=un(-lin.as_expr().subs(n,0))
    if u.gcd(proj).degree()!=0:raise ArithmeticError('exceptional fiber')
    # Every projected root lifts and the linear relation is necessary.
    for h0 in (ff,gg):
        val=un(0);mul=un(1)
        for i in range(h0.degree(),-1,-1):
            val=(val*v+mul*un(h0.as_expr().coeff(n,i))).rem(proj)
            mul=(mul*u).rem(proj)
        assert val.is_zero
    print('exact common root modulo degree 45 checked. U =',U0)
    intervals=proj.intervals(inf=s.Rational(1,2),eps=s.Rational(1,10**90))
    guards=[poly(k).as_dict() for k in (D,B,Z,n,Y,D*Z-Y,1-4*n,H,e*(U0-e)-H)]
    def evaluate(dic,x,y):
        def power(w,j):
            t=I(1)
            for _ in range(j):t=t*w
            return t
        return sum((power(x,i)*power(y,j)*a for (i,j),a in dic.items()),I(0))
    found=[]
    for (lo,hi),mult in intervals:
        if lo<=s.Rational(1,2):raise ArithmeticError('left endpoint')
        zz=I(lo,hi);nn=horner(v.all_coeffs(),zz)/horner(u.all_coeffs(),zz)
        vals=[evaluate(dic,nn,zz) for dic in guards]
        signs=[v0.sign() for v0 in vals]
        print('z',lo.evalf(18),'signs D B Z n Y DZ-Y 1-4n H Hmax-H',signs)
        if min(signs[:4]+signs[5:6])>0 and min(signs[4],signs[6],signs[8])>=0:
            found.append(vals[7])
    for raw,expected in inputs:
        x=s.Rational(raw)/total
        spec=(x,U0-x,j,-c,-e)
        passed=any((w-x*(U0-x)).sign()>=0 for w in found)
        comparison=raw98.decision(spec)
        print('r',raw,'45 degree',passed,'98 degree',comparison)
        assert expected==passed==comparison[0] and comparison[1]=='(19)'
    if total==2207:
        assert len(found)==1
        w=found[0]
        print('unique R threshold at scale 2207 (decimal display only)',(total*(U0+s.sqrt((U0**2-4*w.l).evalf(40)))/2).evalf(23))
    return proj

if __name__=='__main__':
    check(*[s.Rational(v,2207) for v in (13353,2920,6816,7250)],
        [(9544,False),('9544.8665',False),('9544.8666',True),(9545,True)],2207)
    check(*[s.Rational(v,286) for v in (1363,350,680,747)],[(1000,True)],286)
