module
public import Persistent.Nodes
public import Persistent.Degree
@[expose] public section
namespace Persistent.Centered
open Polynomial Matrix
noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R] [Infinite R] (a b c d e h z : R)
theorem low : Low (red a b c d e h z) (G a b c d e h z) (c*d) (3*z-1) := by
  constructor
  · rw [red_eq]
    simp only [coeff_add,coeff_C_mul_X_pow,coeff_C]
    norm_num only [ite_true,ite_false,add_zero]
    exact ⟨-4*(3*z-2),by unfold f0; ring⟩
  · rw [red_eq]
    simp only [coeff_add,coeff_C_mul_X_pow,coeff_C]
    norm_num only [ite_true,ite_false,add_zero,zero_add]
    unfold r1
    apply dvd_sub
    · apply dvd_mul_of_dvd_right
      unfold f1; rw [neg_mul]; exact dvd_mul_of_dvd_left (dvd_neg.mpr dvd_rfl) _
    · apply dvd_mul_of_dvd_right
      exact ⟨-(2*z-1)*(3*z-1),by unfold g0; ring⟩
  · simp only [G,coeff_add,coeff_C_mul_X_pow,coeff_C]
    norm_num only [ite_true,ite_false,add_zero]
    exact ⟨-(2*z-1),by unfold g0; ring⟩

theorem high : High (red a b c d e h z) (G a b c d e h z) a := by
  constructor
  · rw [red_eq]
    simp only [coeff_add,coeff_C_mul_X_pow,coeff_C]
    norm_num
  · rw [red_eq]
    simp only [coeff_add,coeff_C_mul_X_pow,coeff_C]
    norm_num
  · rw [red_eq]
    simp only [coeff_add,coeff_C_mul_X_pow,coeff_C]
    norm_num
  · rw [topG]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

def res := resultant (F a b c d z) (G a b c d e h z) 7 4
def subres := resultant (red a b c d e h z) (G a b c d e h z) 6 4

omit [IsDomain R] [Infinite R] in
theorem map_evalF {S : Type*} [CommRing S] (φ : R →+* S) (x : R) :
    φ ((F a b c d z).eval x)=(F (φ a) (φ b) (φ c) (φ d) (φ z)).eval (φ x) := by
  simp only [evalF,map_add,map_sub,map_mul,map_pow,map_ofNat]
omit [IsDomain R] [Infinite R] in
theorem map_evalG {S : Type*} [CommRing S] (φ : R →+* S) (x : R) :
    φ ((G a b c d e h z).eval x)=(G (φ a) (φ b) (φ c) (φ d) (φ e) (φ h) (φ z)).eval (φ x) := by
  simp only [evalG,map_add,map_sub,map_mul,map_pow,map_ofNat]
omit [IsDomain R] [Infinite R] in
theorem map_res {S : Type*} [CommRing S] [IsDomain S] [Infinite S] (φ : R →+* S)
    (hs : Function.Surjective φ) :
    φ (res a b c d e h z)=res (φ a) (φ b) (φ c) (φ d) (φ e) (φ h) (φ z) := by
  have eqF : (F a b c d z).map φ=F (φ a) (φ b) (φ c) (φ d) (φ z) := by
    apply Polynomial.funext
    intro y; obtain ⟨x,rfl⟩ := hs y
    rw [eval_map_apply,map_evalF]
  have eqG : (G a b c d e h z).map φ=G (φ a) (φ b) (φ c) (φ d) (φ e) (φ h) (φ z) := by
    apply Polynomial.funext
    intro y; obtain ⟨x,rfl⟩ := hs y
    rw [eval_map_apply,map_evalG]
  rw [res,← resultant_map_map,eqF,eqG]; rfl

end
end Persistent.Centered
