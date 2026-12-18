module
public import Persistent.Reduce
@[expose] public section
namespace Persistent.Centered
open Polynomial Matrix
noncomputable section
variable {R : Type*} [CommRing R] [IsDomain R]
local notation "Mat" => Matrix (Fin 10) (Fin 10) R

theorem scaled_dvd (M : Mat) (r c : Fin 10 → R) {q : R}
    (hn : ∏ i,r i ≠ 0) (he : ∏ i,c i = (∏ i,r i)*q)
    (hm : ∀ i j, c j ∣ r i*M i j) : q ∣ M.det := by
  choose t ht using hm
  let A : Mat := Matrix.of t
  have h : diagonal r*M=A*diagonal c := by
    ext i j; rw [diagonal_mul,mul_diagonal,ht,mul_comm]; rfl
  have hh := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_mul,det_diagonal,det_diagonal,he] at hh
  exact ⟨A.det, mul_left_cancel₀ hn (hh.trans (by ring))⟩

def syl (P Q : R[X]) : Mat := (sylvester P Q 6 4)ᵀ

structure Low (P Q : R[X]) (p L : R) : Prop where
  p0 : p^2*L ∣ P.coeff 0
  p1 : p ∣ P.coeff 1
  q0 : p*L ∣ Q.coeff 0

structure High (P Q : R[X]) (a : R) : Prop where
  p4 : a ∣ P.coeff 4
  p5 : a^2 ∣ P.coeff 5
  p6 : a^3 ∣ P.coeff 6
  q4 : a ∣ Q.coeff 4

def lowRow (p : R) (i : Fin 10) : R := if i=0 then p else 1
def lowCol (p L : R) (j : Fin 10) : R := if j=0 then p^2*L else if j=1 then p else 1
def highRow (a : R) (i : Fin 10) : R := if i=4 then a else if i=5 then a^2 else 1
def highCol (a : R) (j : Fin 10) : R := if j=7 then a else if j=8 then a^2 else if j=9 then a^3 else 1

variable {P Q : R[X]} {p L a : R}
omit [IsDomain R] in
theorem low_entries (h : Low P Q p L) (i j : Fin 10) :
    lowCol p L j ∣ lowRow p i*syl P Q i j := by
  have hp0 : p ∣ P.coeff 0 := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) L) h.p0
  have hq0 : p ∣ Q.coeff 0 := dvd_trans (dvd_mul_right _ _) h.q0
  have hq : p^2*L ∣ p*Q.coeff 0 := by rw [sq,mul_assoc]; exact mul_dvd_mul_left p h.q0
  by_cases hj : j=0 ∨ j=1
  · rcases hj with rfl|rfl <;> induction i using @Fin.addCases 6 4 <;>
      simp only [syl,Matrix.transpose_apply,sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right] <;>
      rename_i i <;> fin_cases i <;>
      norm_num [lowCol,lowRow,Set.mem_Icc] <;>
      first | exact h.p0 | exact h.p1 | exact hq | exact hp0 | exact hq0
  · push Not at hj; simp [lowCol,hj.1,hj.2]

omit [IsDomain R] in
theorem high_entries (h : High P Q a) (i j : Fin 10) :
    highCol a j ∣ highRow a i*syl P Q i j := by
  have h5 : a ∣ P.coeff 5 := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) h.p5
  have h6 : a ∣ P.coeff 6 := dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0)) h.p6
  have h62 : a^2 ∣ P.coeff 6 := dvd_trans (pow_dvd_pow a (by decide : 2 ≤ 3)) h.p6
  have g4 : a^2 ∣ a*Q.coeff 4 := by rw [sq]; exact mul_dvd_mul_left a h.q4
  have g5 : a^3 ∣ a^2*Q.coeff 4 := by rw [pow_succ]; exact mul_dvd_mul_left _ h.q4
  by_cases hj : j=7 ∨ j=8 ∨ j=9
  · rcases hj with rfl|rfl|rfl <;> induction i using @Fin.addCases 6 4 <;>
      simp only [syl,Matrix.transpose_apply,sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right] <;>
      rename_i i <;> fin_cases i <;>
      norm_num [highCol,highRow,Set.mem_Icc] <;>
      first | exact h.p4 | exact h.p5 | exact h.p6 | exact h.q4 | exact g4 | exact g5
            | exact h5 | exact h6 | exact h62 | exact dvd_mul_of_dvd_left (dvd_pow_self a (by decide : 2 ≠ 0)) _
  · push Not at hj; simp [highCol,hj.1,hj.2.1,hj.2.2]

theorem universal_factors (lo : Low P Q p L) (hi : High P Q a) (hp : p ≠ 0) (ha : a ≠ 0) :
    p^2*L*a^3 ∣ resultant P Q 6 4 := by
  rw [resultant,← det_transpose]
  apply scaled_dvd (syl P Q) (fun i => lowRow p i*highRow a i)
    (fun j => lowCol p L j*highCol a j)
  · simp [Fin.prod_univ_succ,lowRow,highRow,hp,ha]
  · simp [Fin.prod_univ_succ,lowCol,highCol,lowRow,highRow]; ring
  · intro i j
    by_cases h : j=0 ∨ j=1
    · have e : highCol a j=1 := by rcases h with rfl|rfl <;> simp [highCol]
      rw [e,mul_one,mul_right_comm]
      exact dvd_mul_of_dvd_left (low_entries lo i j) _
    · push Not at h
      rw [show lowCol p L j=1 by simp [lowCol,h.1,h.2],one_mul,mul_assoc]
      exact dvd_mul_of_dvd_right (high_entries hi i j) _
end
end Persistent.Centered
