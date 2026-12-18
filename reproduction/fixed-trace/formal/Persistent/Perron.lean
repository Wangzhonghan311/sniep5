module
public import Sniep5.McDonaldNeumann
public import Sniep5.LoewyMcDonaldGraphs
@[expose] public section
namespace Persistent
open Sniep5 Sniep5.LoewyMcDonald Matrix
local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ

noncomputable def rowVec (Q : Mat) (i : Fin 5) : Spec5 := Qᵀ *ᵥ Pi.single i 1

theorem rowDot {Q : Mat} (hQ : Qᵀ*Q=1) (i j : Fin 5) :
    rowVec Q i ⬝ᵥ rowVec Q j = if i=j then 1 else 0 := by
  unfold rowVec
  rw [orthogonal_dot (Q:=Qᵀ) (by rw [transpose_transpose,mul_eq_one_comm.mp hQ])]
  simp [Pi.single_apply,dotProduct,eq_comm]

theorem perron_sign {M Q : Mat} {lam : Spec5} (hm : IsSymmNonneg5 M)
    (sp : HasSpectrum5 M lam) (ho : IsOrdered5 lam) (hl : StrictLowTrace lam)
    (hQ : Qᵀ*Q=1) (hM : M = Qᵀ*diagonal lam*Q) :
    ∃ p : Spec5, (∀ i, 0 < p i) ∧ (p=rowVec Q 0 ∨ p= -rowVec Q 0) := by
  obtain ⟨σ,cy⟩ := positive_five_cycle hm sp ho (sp.trace_eq ▸ hl.2)
  let r := lam 0
  let A := M+r • (1 : Mat)
  have hr : 0 < r := (hl.1.trans hl.2).trans_le (ho.2.1.trans ho.1)
  have hn (i j) : 0 ≤ A i j := add_nonneg (hm.2 i j)
    (mul_nonneg hr.le (by by_cases h : i=j <;> simp [Matrix.one_apply,h]))
  have he (i j : Fin 5) (h : i=j ∨ j=i+2 ∨ i=j+2) : 0 < A (σ i) (σ j) := by
    rcases h with rfl|rfl|rfl
    · simpa [A] using add_pos_of_nonneg_of_pos (hm.2 (σ i) (σ i)) hr
    · exact add_pos_of_pos_of_nonneg (cy _) (mul_nonneg hr.le
        (by by_cases h : σ i=σ (i+2) <;> simp [Matrix.one_apply,h]))
    · exact add_pos_of_pos_of_nonneg (by rw [hm.1.apply]; exact cy _) (mul_nonneg hr.le
        (by by_cases h : σ (j+2)=σ j <;> simp [Matrix.one_apply,h]))
  have hp (i j) : 0 < (A*A) i j := by
    obtain ⟨s,rfl⟩ := σ.surjective i
    obtain ⟨t,rfl⟩ := σ.surjective j
    have cover : ∀ s t : Fin 5, ∃ k : Fin 5,
        (s=k ∨ k=s+2 ∨ s=k+2) ∧ (k=t ∨ t=k+2 ∨ k=t+2) := by decide
    obtain ⟨k,h1,h2⟩ := cover s t
    exact Finset.sum_pos' (f:=fun i => A (σ s) i*A i (σ t)) (fun i _ => mul_nonneg (hn (σ s) i) (hn i (σ t)))
      ⟨σ k,Finset.mem_univ _,mul_pos (he s k h1) (he k t h2)⟩
  let μ : Spec5 := fun i => lam i+r
  have hh : A=Qᵀ*diagonal μ*Q := by
    have ed : diagonal μ=diagonal lam+r • (1 : Mat) := by
      ext i j
      by_cases h : i=j <;> simp [μ,h]
    rw [ed,mul_add,add_mul,Matrix.mul_smul,smul_mul_assoc,mul_one,hQ]
    exact congrArg (fun B : Mat => B+r • (1 : Mat)) hM
  have ha : A*A=Qᵀ*diagonal (μ*μ)*Q := by
    rw [hh]
    simp only [mul_assoc]
    rw [← mul_assoc Q Qᵀ,mul_eq_one_comm.mp hQ,one_mul,← mul_assoc (diagonal μ),
      diagonal_mul_diagonal]
    rfl
  have hu : Antitone (μ*μ) := by
    intro i j hij
    have h := antitone_of_ordered ho hij
    have hj : 0 ≤ μ j := by
      have hw := (RealizableSpec5.abs_le_perron ⟨M,hm,sp⟩ ho j)
      unfold μ r
      linarith [neg_le_abs (lam j)]
    have hij' : μ j ≤ μ i := add_le_add_left h _
    exact mul_self_le_mul_self hj hij'
  apply positive_top_eigenvector hp hQ ha hu _ _ (eigenvector_of_diagonalization hQ ha 0)
  intro h
  have hc := rowDot hQ 0 0
  change rowVec Q 0 = 0 at h
  simp [h] at hc
end Persistent
