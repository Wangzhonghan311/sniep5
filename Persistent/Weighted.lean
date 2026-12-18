module
public import Persistent.Projection
public import Mathlib.Algebra.Polynomial.Reverse
@[expose] public section
namespace Persistent.Weighted
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R] (U Q T h z e : R)
def K (x : R) := e^2*(U*(U-1)-Q)-x
def J (x : R) := (U-1)*x-e^2*(U*Q+T)
def s := 6*z-2*e
def D (x : R) := -4*z^3+3*e*z^2+2*K U Q e x*z-e*J U Q T e x
def n (x : R) := -z^2+2*e*z+2*K U Q e x-3*J U Q T e x
def B (x : R) := s z e*(z^2-e*z)+e*n U Q T z e x
def W (x : R) := h*(D U Q T z e x+B U Q T z e x)
def Z (x : R) :=
  let d := D U Q T z e x
  let a := s z e
  2*W U Q T h z e x*(2*d+a*z^2)-2*e*n U Q T z e x*d-e^2*(e^2*U*T+Q*x)*a^2
def Y (x : R) :=
  let d := D U Q T z e x
  let w := W U Q T h z e x
  (w+d)*Z U Q T h z e x-2*w*d*B U Q T z e x
def f (x : R) :=
  let d := D U Q T z e x
  let k := Z U Q T h z e x
  n U Q T z e x*Y U Q T h z e x^2-e*s z e*W U Q T h z e x*d*k*(k-d*B U Q T z e x)
def g (x : R) :=
  let b := B U Q T z e x
  let d := D U Q T z e x
  let w := W U Q T h z e x
  let a := s z e
  let r := n U Q T z e x
  e^3*T*x*a^3*b-8*d*r*w*b-(e*d*a+2*w*z*a-4*r*(w+d))*Z U Q T h z e x

def F : R[X] := f (C U) (C Q) (C T) (C h) (C z) (C e) X
def G : R[X] := g (C U) (C Q) (C T) (C h) (C z) (C e) X
def res := resultant (F U Q T h z e) (G U Q T h z e) 7 4

set_option maxHeartbeats 900000
theorem degF : (F U Q T h z e).natDegree ≤ 7 := by
  unfold F f Y Z W B D n K J s
  dsimp only
  compute_degree
theorem degG : (G U Q T h z e).natDegree ≤ 4 := by
  unfold G g Z W B D n K J s
  dsimp only
  compute_degree

theorem evalF (x : R) : (F U Q T h z e).eval x=f U Q T h z e x := by
  simp only [F,f,Y,Z,W,B,D,n,K,J,s,eval_mul,eval_sub,eval_add,eval_pow,eval_neg,
    eval_C,eval_X,eval_one,eval_ofNat]
theorem evalG (x : R) : (G U Q T h z e).eval x=g U Q T h z e x := by
  simp only [G,g,Z,W,B,D,n,K,J,s,eval_mul,eval_sub,eval_add,eval_pow,eval_neg,
    eval_C,eval_X,eval_one,eval_ofNat]

variable {S : Type*} [CommRing S] (φ : R →+* S)
theorem mapF : (F U Q T h z e).map φ=F (φ U) (φ Q) (φ T) (φ h) (φ z) (φ e) := by
  simp only [F,f,Y,Z,W,B,D,n,K,J,s,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,
    Polynomial.map_pow,Polynomial.map_neg,Polynomial.map_C,Polynomial.map_X,
    Polynomial.map_one,Polynomial.map_ofNat]
theorem mapG : (G U Q T h z e).map φ=G (φ U) (φ Q) (φ T) (φ h) (φ z) (φ e) := by
  simp only [G,g,Z,W,B,D,n,K,J,s,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,
    Polynomial.map_pow,Polynomial.map_neg,Polynomial.map_C,Polynomial.map_X,
    Polynomial.map_one,Polynomial.map_ofNat]
theorem map_res : φ (res U Q T h z e)=res (φ U) (φ Q) (φ T) (φ h) (φ z) (φ e) := by
  rw [res,← resultant_map_map,mapF,mapG]; rfl
end
end Persistent.Weighted
