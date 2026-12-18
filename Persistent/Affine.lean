module
public import Persistent.Centered
@[expose] public section
namespace Persistent.Change
open Polynomial
noncomputable section
section
variable {R : Type*} [CommRing R] (U Q T z i j : R)
def s := 6*z-2
def v := -s z*i
def a := (2*z+U-1)*i
def H := (-z^2+2*z+2*U*(U-1)+(3*U-2)*Q+3*T-s z*(z-z^2))*i
def d := (U*(U-1)-Q-H U Q T z i-2*z^2+z+(z-z^2))*j
def c := 2*d U Q T z i j^2+d U Q T z i j*(z^2-2*(z-z^2))-U*T-Q*H U Q T z i
def b := 4*a U z i*d U Q T z i j+a U z i*(z^2-2*(z-z^2))+z^2-Q*v z i
def e := T*H U Q T z i
def h := T*v z i
def F := Centered.F (a U z i) (b U Q T z i j) (c U Q T z i j) (d U Q T z i j) z
def G := Centered.G (a U z i) (b U Q T z i j) (c U Q T z i j) (d U Q T z i j)
  (e U Q T z i) (h T z i) z
end

variable (U Q T z i x : ℝ)
set_option maxHeartbeats 1300000

theorem basic (hi : (3*U-1)*i=1) :
    let H' := H U Q T z i+v z i*x
    Weighted.n U Q T z 1 H'=s z*(z-z^2+x) ∧
    Weighted.D U Q T z 1 H'=s z*(d U Q T z i (1/3)+a U z i*x) := by
  have n0 : (3*U-1)*H U Q T z i= -z^2+2*z+2*U*(U-1)+(3*U-2)*Q+3*T-s z*(z-z^2) := by
    unfold H
    rw [mul_left_comm,hi,mul_one]
  have v0 : (3*U-1)*v z i= -s z := by unfold v; rw [mul_left_comm,hi,mul_one]
  have a0 : 3*a U z i=1-v z i := by
    unfold a v s; linear_combination hi
  dsimp only
  unfold s at n0 v0
  constructor
  · unfold Weighted.n Weighted.K Weighted.J s
    linear_combination -n0-x*v0
  · unfold Weighted.D Weighted.K Weighted.J s d
    linarith only [n0,congrArg (fun k => x*k) v0,congrArg (fun k => (6*z-2)*x*k) a0]

theorem transform (hi : (3*U-1)*i=1) :
    let H' := H U Q T z i+v z i*x
    4*(Weighted.F U Q T (1/2) z 1).eval H'=s z^7*(F U Q T z i (1/3)).eval x ∧
    (Weighted.G U Q T (1/2) z 1).eval H'=s z^4*(G U Q T z i (1/3)).eval x := by
  let r := H U Q T z i+v z i*x
  let D := d U Q T z i (1/3)+a U z i*x
  let n := z-z^2+x
  let Z := c U Q T z i (1/3)+b U Q T z i (1/3)*x+2*a U z i^2*x^2
  let Y := (3*D+x)*Z-2*(D+x)*D*x
  have es : Weighted.s z 1=s z := by unfold Weighted.s s; ring
  obtain ⟨en,ed⟩ := basic U Q T z i x hi
  change Weighted.n U Q T z 1 r=s z*n at en
  change Weighted.D U Q T z 1 r=s z*D at ed
  have eb : Weighted.B U Q T z 1 r=s z*x := by unfold Weighted.B; rw [es,en]; unfold n; ring
  have ew : Weighted.W U Q T (1/2) z 1 r=s z*(D+x)/2 := by
    unfold Weighted.W; rw [ed,eb]; ring
  have ez : Weighted.Z U Q T (1/2) z 1 r=s z^2*Z := by
    unfold Weighted.Z; dsimp only
    rw [ed,es,ew,en]
    unfold Z c b D r n
    ring
  have ey : Weighted.Y U Q T (1/2) z 1 r=s z^3*Y/2 := by
    unfold Weighted.Y; dsimp only
    rw [ed,ew,ez,eb]; unfold Y; ring
  constructor
  · rw [Weighted.evalF,F,Centered.evalF]
    unfold Weighted.f; dsimp only
    rw [ed,ez,en,ey,es,ew,eb]
    unfold Y Z D n; ring
  · rw [Weighted.evalG,G,Centered.evalG]
    unfold Weighted.g; dsimp only
    rw [eb,ed,ew,es,en,ez]
    unfold Z D n e h; ring

theorem deg_pair (hu : 2 < U) (hz : U < z) (hi : (3*U-1)*i=1) :
    (F U Q T z i (1/3)).natDegree=7 ∧ (G U Q T z i (1/3)).natDegree=4 := by
  have ip : 0 < i := pos_of_mul_pos_right (by linarith : 0 < (3*U-1)*i) (by linarith)
  have ha : 1 < a U z i := by unfold a; nlinarith
  have he : 0 < 3*a U z i^2-1 := by nlinarith
  have ap : 0 < a U z i := by linarith
  constructor
  · apply natDegree_eq_of_le_of_coeff_ne_zero (Centered.degF ..)
    rw [Centered.topF]; positivity
  · apply natDegree_eq_of_le_of_coeff_ne_zero (Centered.degG ..)
    rw [Centered.topG]; positivity
end
end Persistent.Change
