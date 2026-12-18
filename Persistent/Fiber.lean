module
public import Persistent.Defs
@[expose] public section
namespace Persistent.Fiber
open Polynomial
noncomputable section
variable (U Q T z : ℝ)
set_option maxHeartbeats 2000000
theorem degF : (F U Q T z).natDegree ≤ 7 := by
  unfold F part Y Z W B D n K J
  compute_degree
theorem degG : (G U Q T z).natDegree ≤ 4 := by
  unfold G Z W B D n K J
  compute_degree
theorem topY : (Y U Q T z).coeff 3 =
    (2*z+U-1)*((3*U-1)^2-3*(2*z+U-1)^2) := by
  unfold Y Z W B D n K J
  compute_degree <;> try decide
  ring
theorem topPart : (part U Q T z).coeff 6 =
    (6*z-2)*((2*z+U-1)+(3*U-1))*(2*z+U-1)^4*(2*(2*z+U-1)-(3*U-1)) := by
  unfold part Z W B D n K J
  compute_degree <;> try decide
  ring
theorem topF : (F U Q T z).coeff 7 =
    -(3*U-1)*(2*z+U-1)^2*((3*U-1)^2-3*(2*z+U-1)^2)^2 := by
  unfold F part Y Z W B D n K J
  compute_degree <;> try decide
  ring

theorem fiber_ne_zero (hu : 2 < U) (hz : 1/2 < z) : F U Q T z ≠ 0 := by
  have ha : 0 < 2*z+U-1 := by linarith
  have hb : 0 < 3*U-1 := by linarith
  intro h
  have t := topF U Q T z
  rw [h,coeff_zero] at t
  have he : (3*U-1)^2-3*(2*z+U-1)^2=0 := by
    by_contra hn
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb.ne')
      (pow_ne_zero 2 ha.ne')) (pow_ne_zero 2 hn)) t.symm
  have hd : (Y U Q T z).natDegree ≤ 2 := by
    have hy : (Y U Q T z).natDegree ≤ 3 := by
      unfold Y Z W B D n K J
      compute_degree
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases e : i = 3
    · rw [e,topY,he,mul_zero]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hn : (n U Q T z).natDegree ≤ 1 := by unfold n K J; compute_degree
  have hd' : (n U Q T z*Y U Q T z^2).natDegree < 6 := by
    exact lt_of_le_of_lt natDegree_mul_le (lt_of_le_of_lt
      (Nat.add_le_add hn (le_trans (natDegree_pow_le ..) (Nat.mul_le_mul_left 2 hd))) (by decide))
  have ne : 2*(2*z+U-1)-(3*U-1) ≠ 0 := by
    intro ee
    rw [show 3*U-1=2*(2*z+U-1) by linarith] at he
    nlinarith [sq_pos_of_pos ha]
  have bad := congrArg (fun p : ℝ[X] => p.coeff 6) h
  simp only [F,coeff_sub,coeff_eq_zero_of_natDegree_lt hd',topPart,coeff_zero,
    zero_sub,neg_eq_zero] at bad
  have hs : 0 < 6*z-2 := by linarith
  exact mul_ne_zero (by positivity) ne bad

end
end Persistent.Fiber
