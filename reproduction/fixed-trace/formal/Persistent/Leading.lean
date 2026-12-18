module
public import Persistent.Scale
public import Persistent.Hensel
@[expose] public section
namespace Persistent.Weighted
open Polynomial
noncomputable section
def q2 : ℝ[X] := 2*X^2+5*X+5
def lin (U : ℝ) : ℝ[X] := C (3*U-1)*X+1
def f₀ (U : ℝ) : ℝ[X] := C (-144)*(X-C 1)^2*q2^2*lin U
def g₁ (U : ℝ) : ℝ[X] := C 48*(lin U*q2+(X-C 1)*(2*X+1))
variable (U Q T : ℝ)
set_option maxHeartbeats 850000
theorem f_at_zero : F U Q T (1/2) 1 0=f₀ U := by
  apply Polynomial.funext
  intro x
  rw [evalF]
  simp [f₀,q2,lin,f,Y,Z,W,B,D,n,K,J,s]
  ring
theorem g_at_zero : G U Q T (1/2) 1 0=(X-C 1)*g₁ U := by
  apply Polynomial.funext
  intro x
  rw [evalG]
  simp [g₁,q2,lin,g,Z,W,B,D,n,K,J,s]
  ring

theorem const_coprime {a : ℝ} (ha : a ≠ 0) (P : ℝ[X]) : IsCoprime (C a) P :=
  ⟨C a⁻¹,0,by rw [← map_mul,inv_mul_cancel₀ ha,map_one,zero_mul,add_zero]⟩

theorem quad_test (P : ℝ[X]) (h : P.eval 1 ≠ 0) (h' : P.eval (-1/2) ≠ 0) :
    IsCoprime P ((X-C 1)*(2*X+1)) := by
  apply (at_linear h).symm.mul_right
  rw [show (2*X+1 : ℝ[X])=C 2*(X-C (-1/2)) by
    apply Polynomial.funext; intro v; simp; ring]
  exact ((const_coprime (by norm_num) P).mul_left (at_linear h')).symm

theorem leading_coprime (hu : 2 < U) : IsCoprime (f₀ U) (g₁ U) := by
  have h1 : IsCoprime q2 ((X-C 1)*(2*X+1)) :=
    quad_test q2 (by norm_num [q2]) (by norm_num [q2])
  have h2 : IsCoprime (lin U) ((X-C 1)*(2*X+1)) := by
    apply quad_test <;> simp [lin] <;> linarith
  have h3 : IsCoprime (X-C (1:ℝ)) (g₁ U) := by
    apply at_linear
    norm_num [g₁,lin,q2]; linarith
  have unit := fun P => (const_coprime (a:=48) (by norm_num) P).symm
  have h4 : IsCoprime q2 (g₁ U) := by
    unfold g₁
    rw [add_comm]
    exact (unit q2).mul_right (h1.add_mul_right_right _)
  have h5 : IsCoprime (lin U) (g₁ U) := by
    unfold g₁
    rw [add_comm,mul_comm (lin U)]
    exact (unit _).mul_right (h2.add_mul_right_right _)
  exact (((const_coprime (by norm_num) _).mul_left h3.pow_left).mul_left h4.pow_left).mul_left h5

theorem leading_degrees (hu : 2 < U) : (f₀ U).natDegree=7 ∧ (g₁ U).natDegree=3 := by
  have h : 0 < 3*U-1 := by linarith
  constructor
  · unfold f₀ q2 lin
    compute_degree <;> first | decide | norm_num
    exact h.ne'
  · unfold g₁ q2 lin
    compute_degree <;> first | decide | norm_num
    exact h.ne'
theorem leading_nonzero (hu : 2 < U) : resultant (f₀ U) (g₁ U) 7 3 ≠ 0 := by
  obtain ⟨df,dg⟩ := leading_degrees U hu
  rw [← df,← dg]
  exact resultant_ne_zero _ _ (leading_coprime U hu)
end
end Persistent.Weighted
