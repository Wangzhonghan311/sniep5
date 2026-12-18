module
public import Persistent.Coefficients
@[expose] public section
namespace Persistent.Centered
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R] (a b c d e h z : R)
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

theorem evalF (x : R) :
    let D := d+a*x
    let Z := c+b*x+2*a^2*x^2
    let Y := (3*D+x)*Z-2*(D+x)*D*x
    (F a b c d z).eval x = (z-z^2+x)*Y^2-2*(D+x)*D*Z*(Z-D*x) := by
  simp only [F,eval_add,eval_C,eval_mul,eval_pow,eval_X]
  unfold f0 f1 f2 f3 f4 f5 f6 f7
  ring
theorem evalG (x : R) :
    let D := d+a*x
    let Z := c+b*x+2*a^2*x^2
    let n := z-z^2+x
    (G a b c d e h z).eval x = (e+h*x)*x-4*D*n*(D+x)*x-
      (D+(D+x)*z-2*n*(3*D+x))*Z := by
  simp only [G,eval_add,eval_C,eval_mul,eval_pow,eval_X]
  unfold g0 g1 g2 g3 g4
  ring

theorem degF : (F a b c d z).natDegree ≤ 7 := by unfold F; compute_degree
theorem degG : (G a b c d e h z).natDegree ≤ 4 := by unfold G; compute_degree
theorem topF : (F a b c d z).coeff 7=4*a^2*(3*a^2-1)^2 := by
  simp only [F,coeff_add,coeff_C_mul_X_pow,coeff_C]; norm_num [f7]
theorem topG : (G a b c d e h z).coeff 4=4*a*(3*a^2-1) := by
  simp only [G,coeff_add,coeff_C_mul_X_pow,coeff_C]; norm_num [g4]

def r1 := 4*f1 a b c d z-m1 a b c d h z*g0 c d z
def r2 := 4*f2 a b c d z-m1 a b c d h z*g1 a b c d e z-m2 a b d z*g0 c d z
def r3 := 4*f3 a b c d z-m1 a b c d h z*g2 a b c d h z-m2 a b d z*g1 a b c d e z-m3 a*g0 c d z

theorem e4 : 4*f4 a b c d z-m1 a b c d h z*g3 a b d z-m2 a b d z*g2 a b c d h z-
    m3 a*g1 a b c d e z=a*high4 a b c d e h z := by
  unfold f4 m1 m2 m3 g1 g2 g3 high4; ring
theorem e5 : 4*f5 a b c d z-m1 a b c d h z*g4 a-m2 a b d z*g3 a b d z-
    m3 a*g2 a b c d h z=a^2*high5 a b d z := by
  unfold f5 m1 m2 m3 g2 g3 g4 high5; ring
theorem e6 : 4*f6 a b d z-m2 a b d z*g4 a-m3 a*g3 a b d z=a^3*high6 a := by
  unfold f6 m2 m3 g3 g4 high6; ring
theorem e7 : 4*f7 a=m3 a*g4 a := by unfold f7 m3 g4; ring

variable [IsDomain R] [Infinite R]
theorem red_eq : red a b c d e h z =
    C (4*f0 c d z)+C (r1 a b c d h z)*X^1+C (r2 a b c d e h z)*X^2+
    C (r3 a b c d e h z)*X^3+C (a*high4 a b c d e h z)*X^4+
    C (a^2*high5 a b d z)*X^5+C (a^3*high6 a)*X^6 := by
  apply Polynomial.funext
  intro x
  rw [← e4,← e5 a b c d h z,← e6 a b d z]
  simp only [red,F,M,G,eval_mul,eval_add,eval_sub,eval_C,eval_pow,eval_X,eval_ofNat,r1,r2,r3]
  linear_combination x^7*e7 a

theorem red_deg : (red a b c d e h z).natDegree ≤ 6 := by rw [red_eq]; compute_degree

theorem reduced_resultant :
    4^4*resultant (F a b c d z) (G a b c d e h z) 7 4 =
      (4*a*(3*a^2-1))*resultant (red a b c d e h z) (G a b c d e h z) 6 4 := by
  have dm : (M a b c d h z).natDegree ≤ 3 := by unfold M; compute_degree
  have r := resultant_add_mul_left (red a b c d e h z) (G a b c d e h z)
    (M a b c d h z) 7 4 (Nat.add_le_add_right dm _) (degG ..)
  rw [show red a b c d e h z+G a b c d e h z*M a b c d h z=C 4*F a b c d z by
    unfold red; rw [map_ofNat]; ring,resultant_C_mul_left] at r
  rw [r,resultant_succ_left_deg _ _ 6 4 (red_deg ..),topG]
  norm_num
end
end Persistent.Centered
