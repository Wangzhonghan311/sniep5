module
public import Persistent.Infinity
public section
namespace Persistent.Weighted
open Polynomial
noncomputable section
local notation "π₀" => (evalRingHom (0:ℝ))
variable (U Q T : ℝ)

theorem infinity_order (hu : 2 < U) : ∃ u : ℝ[X], atInf U Q T=X^3*u ∧ u.eval 0 ≠ 0 := by
  let P := F (C U) (C Q) (C T) (C (1/2)) 1 X
  let V := G (C U) (C Q) (C T) (C (1/2)) 1 X
  have ep : P.map π₀=f₀ U := by
    unfold P
    rw [mapF]; simp only [coe_evalRingHom,eval_C,eval_X,eval_one]; exact f_at_zero ..
  have eq : V.map π₀=(X-C 1)*g₁ U := by
    unfold V
    rw [mapG]; simp only [coe_evalRingHom,eval_C,eval_X,eval_one]; exact g_at_zero ..
  let a := 1+X*C (-(U+4)/2)
  have ha : a.eval 0=1 := by simp [a]
  have da : a.derivative.eval 0= -(U+4)/2 := by simp [a,derivative_mul]
  have he : X^2 ∣ V.eval a := by
    unfold V; rw [evalG]
    exact (jets U Q T a ha da).2.2.2.2.2.2.2
  have hd : (V.map π₀).derivative.eval 1 ≠ 0 := by
    rw [eq,derivative_mul]
    simp only [map_sub,derivative_X,derivative_C,sub_zero,one_mul,eval_add,eval_mul,
      eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
    norm_num [g₁,lin,q2]; linarith
  obtain ⟨b,hb,db,hv⟩ := lift4 V a ha he hd
  obtain ⟨v,hf,hn⟩ := leading_value U Q T b hb (db.trans da)
  exact res_lift (degF ..) (degG ..) hb hv ep eq (leading_degrees U hu).2
    (leading_nonzero U hu) hf (by rw [hn]; have : 0 < U := (by linarith); positivity)

private theorem reverse_eval (P : ℝ[X]) {x : ℝ} (hx : x ≠ 0) :
    P.reverse.eval x = x^P.natDegree * P.eval x⁻¹ := by
  let := invertibleOfNonzero (inv_ne_zero hx)
  have h := eval₂_reverse_mul_pow (RingHom.id ℝ) x⁻¹ P
  simp only [invOf_eq_inv,inv_inv,eval₂_id,inv_pow] at h
  field_simp at h
  simpa only [one_div] using h

theorem degree98 (hu : 2 < U) : (raw U Q T).natDegree=98 := by
  obtain ⟨P,e,h⟩ := infinity_order U Q T hu
  have c0 : P.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
  have np : P ≠ 0 := fun hh => c0 (by rw [hh,coeff_zero])
  have nr : P.reverse ≠ 0 := mt reverse_eq_zero.mp np
  have eq : raw U Q T * X^P.natDegree = P.reverse * X^98 := by
    apply eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite U).mono ?_
    intro x hx
    change U < x at hx
    have x0 : x ≠ 0 := by linarith
    have he := reciprocal U Q T x hu hx
    rw [e,eval_mul,eval_pow,eval_X] at he
    have hv : P.eval x⁻¹*x^98=(raw U Q T).eval x := by
      simp only [inv_pow] at he
      field_simp at he
      simpa only [one_div,mul_comm] using he
    change eval x (_*_) = eval x (_*_)
    simp only [eval_mul,eval_pow,eval_X,reverse_eval P x0,← hv]
    ring
  have nR : raw U Q T ≠ 0 := fun hh => mul_ne_zero nr (pow_ne_zero _ X_ne_zero)
    (eq.symm.trans (by rw [hh,zero_mul]))
  have hd := congrArg natDegree eq
  rw [natDegree_mul_X_pow _ nR,natDegree_mul_X_pow _ nr,reverse_natDegree,
    natTrailingDegree_eq_zero.mpr (Or.inr c0),Nat.sub_zero] at hd
  omega
end
end Persistent.Weighted
