module
public import Persistent.Weighted
@[expose] public section
namespace Persistent.Weighted
open Polynomial
noncomputable section
variable (U Q T z : ℝ)

theorem fiberF : F U Q T (1/2) z 1=Fiber.F U Q T z := by
  apply Polynomial.funext
  intro x
  rw [evalF]
  simp only [f,Y,Z,W,B,D,n,K,J,s,Fiber.F,Fiber.part,Fiber.Y,Fiber.Z,Fiber.W,Fiber.B,
    Fiber.D,Fiber.n,Fiber.K,Fiber.J,eval_X,eval_C,eval_ofNat,eval_mul,eval_sub,eval_add,
    eval_pow,one_pow,one_mul,mul_one]
theorem fiberG : G U Q T (1/2) z 1=Fiber.G U Q T z := by
  apply Polynomial.funext
  intro x
  rw [evalG]
  simp only [g,Z,W,B,D,n,K,J,s,Fiber.G,Fiber.Z,Fiber.W,Fiber.B,
    Fiber.D,Fiber.n,Fiber.K,Fiber.J,eval_X,eval_C,eval_ofNat,eval_mul,eval_sub,eval_add,
    one_pow,one_mul,mul_one]

theorem topG : (Fiber.G U Q T z).coeff 4 =
    (-4)*(2*z+U-1)*((3*U-1)^2-3*(2*z+U-1)^2)*(3*U-1) := by
  unfold Fiber.G Fiber.Z Fiber.W Fiber.B Fiber.D Fiber.n Fiber.K Fiber.J
  compute_degree <;> try decide
  ring

theorem true_degrees (hu : 2 < U) (hz : U < z) :
    (F U Q T (1/2) z 1).natDegree=7 ∧ (G U Q T (1/2) z 1).natDegree=4 := by
  have ha : 0 < 2*z+U-1 := by linarith
  have hb : 0 < 3*U-1 := by linarith
  have ne : (3*U-1)^2-3*(2*z+U-1)^2 ≠ 0 := by
    have ht : 3*U-1 < 2*z+U-1 := by linarith
    nlinarith
  rw [fiberF,fiberG]
  constructor
  · apply natDegree_eq_of_le_of_coeff_ne_zero (Fiber.degF ..)
    rw [Fiber.topF]; exact mul_ne_zero (by exact mul_ne_zero (neg_ne_zero.mpr hb.ne') (by positivity)) (pow_ne_zero _ ne)
  · apply natDegree_eq_of_le_of_coeff_ne_zero (Fiber.degG ..)
    rw [topG]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') ne) hb.ne'

variable (h e x a : ℝ)
theorem scale_K : K U Q (a*e) (a^2*x)=a^2*K U Q e x := by
  unfold K
  ring
theorem scale_J : J U Q T (a*e) (a^2*x)=a^2*J U Q T e x := by
  unfold J
  ring
theorem scale_s : s  (a*z) (a*e)=a^1*s  z e := by
  unfold s
  ring
theorem scale_D : D U Q T (a*z) (a*e) (a^2*x)=a^3*D U Q T z e x := by
  unfold D
  rw [scale_K,scale_J]
  ring
theorem scale_n : n U Q T (a*z) (a*e) (a^2*x)=a^2*n U Q T z e x := by
  unfold n
  rw [scale_K,scale_J]
  ring
theorem scale_B : B U Q T (a*z) (a*e) (a^2*x)=a^3*B U Q T z e x := by
  unfold B
  rw [scale_s,scale_n]
  ring
theorem scale_W : W U Q T h (a*z) (a*e) (a^2*x)=a^3*W U Q T h z e x := by
  unfold W
  rw [scale_D,scale_B]
  ring
theorem scale_Z : Z U Q T h (a*z) (a*e) (a^2*x)=a^6*Z U Q T h z e x := by
  unfold Z
  dsimp only
  rw [scale_D,scale_s,scale_W,scale_n]
  ring
theorem scale_Y : Y U Q T h (a*z) (a*e) (a^2*x)=a^9*Y U Q T h z e x := by
  unfold Y
  dsimp only
  rw [scale_D,scale_W,scale_Z,scale_B]
  ring
theorem scale_f : f U Q T h (a*z) (a*e) (a^2*x)=a^20*f U Q T h z e x := by
  unfold f
  dsimp only
  rw [scale_D,scale_Z,scale_n,scale_Y,scale_s,scale_W,scale_B]
  ring
theorem scale_g : g U Q T h (a*z) (a*e) (a^2*x)=a^11*g U Q T h z e x := by
  unfold g
  dsimp only
  rw [scale_D,scale_B,scale_W,scale_s,scale_n,scale_Z]
  ring

theorem scale_res (hu : 2 < U) (hz : U < z) (ha : a ≠ 0) :
    res U Q T (1/2) (a*z) (a*1)=a^101*res U Q T (1/2) z 1 := by
  obtain ⟨df,dg⟩ := true_degrees U Q T z hu hz
  have ef : F U Q T (1/2) (a*z) (a*1)=C (a^6)*(F U Q T (1/2) z 1).scaleRoots (a^2) := by
    apply Polynomial.funext
    intro v
    obtain ⟨y,rfl⟩ : ∃ y, v=a^2*y := ⟨v/a^2,by field_simp⟩
    rw [eval_mul,eval_C,scaleRoots_eval_mul,df,evalF,evalF,scale_f]; ring
  have eg : G U Q T (1/2) (a*z) (a*1)=C (a^3)*(G U Q T (1/2) z 1).scaleRoots (a^2) := by
    apply Polynomial.funext
    intro v
    obtain ⟨y,rfl⟩ : ∃ y, v=a^2*y := ⟨v/a^2,by field_simp⟩
    rw [eval_mul,eval_C,scaleRoots_eval_mul,dg,evalG,evalG,scale_g]; ring
  have eq := resultant_scaleRoots (F U Q T (1/2) z 1) (G U Q T (1/2) z 1) (a^2)
  rw [natDegree_scaleRoots,natDegree_scaleRoots,df,dg] at eq
  unfold res
  rw [ef,eg,resultant_C_mul_left,resultant_C_mul_right,eq]; ring

def raw := res (C U) (C Q) (C T) (C (1/2)) X 1
def atInf := res (C U) (C Q) (C T) (C (1/2)) 1 X

theorem eval_raw : (raw U Q T).eval z=resultant (Fiber.F U Q T z) (Fiber.G U Q T z) 7 4 := by
  change evalRingHom z (raw U Q T)=_
  rw [raw,map_res]
  simp only [coe_evalRingHom,eval_C,eval_X,eval_one]
  rw [res,fiberF,fiberG]

theorem reciprocal (hu : 2 < U) (hz : U < z) :
    (atInf U Q T).eval z⁻¹=(z⁻¹)^101*(raw U Q T).eval z := by
  have h : z ≠ 0 := by linarith
  change evalRingHom z⁻¹ (atInf U Q T)=_ * evalRingHom z (raw U Q T)
  rw [raw,atInf,map_res,map_res]
  simp only [coe_evalRingHom,eval_C,eval_X,eval_one]
  simpa only [inv_mul_cancel₀ h,mul_one] using scale_res U Q T z z⁻¹ hu hz (inv_ne_zero h)
end
end Persistent.Weighted
