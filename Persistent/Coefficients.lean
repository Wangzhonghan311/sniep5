module
public import Persistent.Weighted
@[expose] public section
namespace Persistent.Centered
open Polynomial
noncomputable section

-- Integer coefficient polynomials in the translated coordinate B.
-- F is four times the normalized f.  D=d+aX, Z=c+bX+2a²X², N=e+hX.
variable {R : Type*} [CommRing R] (a b c d e h z : R)
set_option maxHeartbeats 5000000
def f0 : R := -c^2*d^2*(3*z - 2)*(3*z - 1)
def f1 : R := -c*d*(18*a*c*z^2 - 18*a*c*z + 4*a*c + 18*b*d*z^2 - 18*b*d*z + 4*b*d - 9*c*d + 6*c*z^2 - 6*c*z + 2*c - 12*d^2*z^2 + 12*d^2*z - 2*d^2)
def f2 : R := -9*a^2*c^2*z^2 + 9*a^2*c^2*z - 2*a^2*c^2 - 36*a^2*c*d^2*z^2 + 36*a^2*c*d^2*z - 8*a^2*c*d^2 - 36*a*b*c*d*z^2 + 36*a*b*c*d*z - 8*a*b*c*d + 18*a*c^2*d - 6*a*c^2*z^2 + 6*a*c^2*z - 2*a*c^2 + 36*a*c*d^2*z^2 - 36*a*c*d^2*z + 6*a*c*d^2 - 9*b^2*d^2*z^2 + 9*b^2*d^2*z - 2*b^2*d^2 + 18*b*c*d^2 - 12*b*c*d*z^2 + 12*b*c*d*z - 4*b*c*d + 12*b*d^3*z^2 - 12*b*d^3*z + 2*b*d^3 + 6*c^2*d - c^2*z^2 + c^2*z - 12*c*d^3 + 16*c*d^2*z^2 - 16*c*d^2*z + 2*c*d^2 - 4*d^4*z^2 + 4*d^4*z
def f3 : R := -72*a^3*c*d*z^2 + 72*a^3*c*d*z - 16*a^3*c*d - 18*a^2*b*c*z^2 + 18*a^2*b*c*z - 4*a^2*b*c - 36*a^2*b*d^2*z^2 + 36*a^2*b*d^2*z - 8*a^2*b*d^2 + 9*a^2*c^2 + 36*a^2*c*d^2 + 12*a^2*c*d*z^2 - 12*a^2*c*d*z - 2*a^2*c*d + 24*a^2*d^3*z^2 - 24*a^2*d^3*z + 4*a^2*d^3 - 18*a*b^2*d*z^2 + 18*a*b^2*d*z - 4*a*b^2*d + 36*a*b*c*d - 12*a*b*c*z^2 + 12*a*b*c*z - 4*a*b*c + 36*a*b*d^2*z^2 - 36*a*b*d^2*z + 6*a*b*d^2 + 6*a*c^2 - 36*a*c*d^2 + 32*a*c*d*z^2 - 32*a*c*d*z + 4*a*c*d - 16*a*d^3*z^2 + 16*a*d^3*z + 9*b^2*d^2 - 6*b^2*d*z^2 + 6*b^2*d*z - 2*b^2*d + 12*b*c*d - 2*b*c*z^2 + 2*b*c*z - 12*b*d^3 + 16*b*d^2*z^2 - 16*b*d^2*z + 2*b*d^2 + c^2 - 16*c*d^2 + 4*c*d*z^2 - 4*c*d*z + 4*d^4 - 8*d^3*z^2 + 8*d^3*z
def f4 : R := -36*a^4*c*z^2 + 36*a^4*c*z - 8*a^4*c - 36*a^4*d^2*z^2 + 36*a^4*d^2*z - 8*a^4*d^2 - 72*a^3*b*d*z^2 + 72*a^3*b*d*z - 16*a^3*b*d + 72*a^3*c*d - 12*a^3*c*z^2 + 12*a^3*c*z - 6*a^3*c + 72*a^3*d^2*z^2 - 72*a^3*d^2*z + 12*a^3*d^2 - 9*a^2*b^2*z^2 + 9*a^2*b^2*z - 2*a^2*b^2 + 18*a^2*b*c + 36*a^2*b*d^2 + 12*a^2*b*d*z^2 - 12*a^2*b*d*z - 2*a^2*b*d - 12*a^2*c*d + 12*a^2*c*z^2 - 12*a^2*c*z + 2*a^2*c - 24*a^2*d^3 + 8*a^2*d^2*z^2 - 8*a^2*d^2*z + 4*a^2*d^2 + 18*a*b^2*d - 6*a*b^2*z^2 + 6*a*b^2*z - 2*a*b^2 + 12*a*b*c - 36*a*b*d^2 + 32*a*b*d*z^2 - 32*a*b*d*z + 4*a*b*d - 32*a*c*d + 4*a*c*z^2 - 4*a*c*z + 16*a*d^3 - 24*a*d^2*z^2 + 24*a*d^2*z + 6*b^2*d - b^2*z^2 + b^2*z + 2*b*c - 16*b*d^2 + 4*b*d*z^2 - 4*b*d*z - 4*c*d + 8*d^3 - 4*d^2*z^2 + 4*d^2*z
def f5 : R := -72*a^5*d*z^2 + 72*a^5*d*z - 16*a^5*d - 36*a^4*b*z^2 + 36*a^4*b*z - 8*a^4*b + 36*a^4*c + 36*a^4*d^2 + 48*a^4*d*z^2 - 48*a^4*d*z + 4*a^4*d + 72*a^3*b*d - 12*a^3*b*z^2 + 12*a^3*b*z - 6*a^3*b + 12*a^3*c - 72*a^3*d^2 + 48*a^3*d*z^2 - 48*a^3*d*z + 8*a^3*d + 9*a^2*b^2 - 12*a^2*b*d + 12*a^2*b*z^2 - 12*a^2*b*z + 2*a^2*b - 12*a^2*c - 8*a^2*d^2 - 16*a^2*d*z^2 + 16*a^2*d*z + 6*a*b^2 - 32*a*b*d + 4*a*b*z^2 - 4*a*b*z - 4*a*c + 24*a*d^2 - 8*a*d*z^2 + 8*a*d*z + b^2 - 4*b*d + 4*d^2
def f6 : R := -4*a*(9*a^5*z^2 - 9*a^5*z + 2*a^5 - 18*a^4*d + a^4 - 9*a^3*b + 12*a^3*d - 6*a^3*z^2 + 6*a^3*z - a^3 - 3*a^2*b + 12*a^2*d + 3*a*b - 4*a*d + a*z^2 - a*z + b - 2*d)
def f7 : R := 4*a^2*(3*a^2 - 1)^2
def F : R[X] :=
  C (f0 c d z) +
  C (f1 a b c d z) * X^1 +
  C (f2 a b c d z) * X^2 +
  C (f3 a b c d z) * X^3 +
  C (f4 a b c d z) * X^4 +
  C (f5 a b c d z) * X^5 +
  C (f6 a b d z) * X^6 +
  C (f7 a) * X^7
def g0 : R := -c*d*(2*z - 1)*(3*z - 1)
def g1 : R := -6*a*c*z^2 + 5*a*c*z - a*c - 6*b*d*z^2 + 5*b*d*z - b*d + 6*c*d - 2*c*z^2 + c*z + 4*d^2*z^2 - 4*d^2*z + e
def g2 : R := -12*a^2*d*z^2 + 10*a^2*d*z - 2*a^2*d - 6*a*b*z^2 + 5*a*b*z - a*b + 6*a*c + 8*a*d*z^2 - 8*a*d*z + 6*b*d - 2*b*z^2 + b*z + 2*c - 4*d^2 + 4*d*z^2 - 4*d*z + h
def g3 : R := -2*(6*a^3*z^2 - 5*a^3*z + a^3 - 6*a^2*d + a^2*z - 3*a*b + 4*a*d - 2*a*z^2 + 2*a*z - b + 2*d)
def g4 : R := 4*a*(3*a^2 - 1)
def G : R[X] :=
  C (g0 c d z) +
  C (g1 a b c d e z) * X^1 +
  C (g2 a b c d h z) * X^2 +
  C (g3 a b d z) * X^3 +
  C (g4 a) * X^4
def m1 : R := -12*a^3*z^4 + 22*a^3*z^3 - 12*a^3*z^2 + 2*a^3*z + 2*a^2*d*z + 2*a^2*d - 2*a^2*z^3 + 2*a^2*z^2 + a*b*z + a*b + 6*a*c + 4*a*z^4 - 8*a*z^3 + 4*a*z^2 + 6*b*d + b*z + 2*c - 4*d^2 - h
def m2 : R := 2*(a^3*z + a^3 + 6*a^2*d + a^2*z + 3*a*b - 4*a*d + b - 2*d)
def m3 : R := 4*a*(3*a^2 - 1)
def M : R[X] :=
  C (m1 a b c d h z) * X^1 +
  C (m2 a b d z) * X^2 +
  C (m3 a) * X^3
def red := 4*F a b c d z - M a b c d h z*G a b c d e h z
def high4 : R := -4*(36*a^5*z^6 - 96*a^5*z^5 + 97*a^5*z^4 - 47*a^5*z^3 + 11*a^5*z^2 - a^5*z - 36*a^4*d*z^4 + 54*a^4*d*z^3 - 38*a^4*d*z^2 + 14*a^4*d*z - 2*a^4*d + 12*a^4*z^5 - 22*a^4*z^4 + 12*a^4*z^3 - 2*a^4*z^2 - 18*a^3*b*z^4 + 27*a^3*b*z^3 - 19*a^3*b*z^2 + 7*a^3*b*z - a^3*b - 3*a^3*c*z + 5*a^3*c + 8*a^3*d^2 + 24*a^3*d*z^4 - 52*a^3*d*z^3 + 34*a^3*d*z^2 - 10*a^3*d*z - 24*a^3*z^6 + 68*a^3*z^5 - 67*a^3*z^4 + 27*a^3*z^3 - 4*a^3*z^2 - 3*a^2*b*d*z + 13*a^2*b*d - 6*a^2*b*z^4 + a^2*b*z^3 + a^2*b*z^2 - 18*a^2*c*d - 3*a^2*c*z + 6*a^2*c - 12*a^2*d^2 + 24*a^2*d*z^4 - 34*a^2*d*z^3 + 16*a^2*d*z^2 - 6*a^2*d*z + 3*a^2*e + 3*a^2*h*z^2 - 2*a^2*h*z + a^2*h - 4*a^2*z^5 + 8*a^2*z^4 - 4*a^2*z^3 + 2*a*b^2 + 2*a*b*d + 6*a*b*z^4 - 13*a*b*z^3 + 7*a*b*z^2 - a*b*z + a*c*z - a*c - 4*a*d^2 - 8*a*d*z^4 + 20*a*d*z^3 - 12*a*d*z^2 + a*h*z + 4*a*z^6 - 12*a*z^5 + 12*a*z^4 - 4*a*z^3 + 2*b^2 + b*d*z - 3*b*d + 2*b*z^4 - 3*b*z^3 + b*z^2 + 6*c*d + c*z - 4*d*z^4 + 8*d*z^3 - 4*d*z^2 - e - h*z^2 + h*z)
def high5 : R := 4*(36*a^4*z^4 - 60*a^4*z^3 + 37*a^4*z^2 - 10*a^4*z + a^4 - 16*a^3*d + 12*a^3*z^3 - 10*a^3*z^2 + 2*a^3*z - 8*a^2*b + 4*a^2*d - 24*a^2*z^4 + 44*a^2*z^3 - 23*a^2*z^2 + 4*a^2*z - 6*a*b + 8*a*d - 4*a*z^3 + 4*a*z^2 + 2*b + 4*z^4 - 8*z^3 + 4*z^2)
def high6 : R := -16*a*(a + 1)*(2*a - 1)
end
end Persistent.Centered
