module

public import Sniep5.ProjectionBound
public import Sniep5.BranchRCells
public import Sniep5.CycleNecessity
public import Sniep5.ClassicalAxioms
public import Sniep5.Fiedler
public import Sniep5.OuterAndShift
public import Sniep5.HPatternExclusion

@[expose] public section

namespace Sniep5

open Matrix Polynomial

noncomputable section

private theorem spectrum_five (lam : Spec5) : spectrumPolynomial lam =
    (X-C (lam 0))*((X-C (lam 1))*((X-C (lam 2))*((X-C (lam 3))*(X-C (lam 4))))) := by
  simp [spectrumPolynomial, Fin.prod_univ_succ]

open Fiedler in
theorem outer_sufficiency {lam : Spec5} (ho : IsOrdered5 lam) (hp : PerronCondition lam)
    (hm : 0 ≤ lam 0 + lam 2 + lam 3) (ht : 0 < trace5 lam) (hout : lam 2 ≤ trace5 lam) :
    RealizableSpec5 lam := by
  obtain ⟨h01,h12,h23,h34⟩ := ho
  obtain ⟨h0,h04⟩ := hp
  rw [trace5_eq] at ht hout
  by_cases h2 : 0 ≤ lam 2
  · have B := four_roots (lam 0) (lam 1) (lam 3) (lam 4) h01 (h23.trans h12) h34
      (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith)
    apply (append B h2 (h12.trans h01)).realizes
    simp only [factors_cons,factors_nil,mul_one,spectrum_five]; ring
  by_cases h1 : lam 1 ≤ 0
  · apply (one_positive (lam 0) [lam 1,lam 2,lam 3,lam 4]
      (by simpa using And.intro h1 ⟨by linarith,by linarith,by linarith⟩)
      (by simp; linarith)).realizes
    simp [factors,spectrumPolynomial,Fin.prod_univ_succ]
  let a := max (lam 1) (-lam 2-lam 3)
  let b := lam 0+lam 1-a
  have ha : a ≤ lam 0 := max_le h01 (by linarith)
  have aq : lam 1 ≤ a := le_max_left ..
  have atail : -lam 2-lam 3 ≤ a := le_max_right ..
  have btail : 0 ≤ b+lam 4 := by
    dsimp [b,a]; rcases le_total (lam 1) (-lam 2-lam 3) with h|h <;> simp [h] <;> linarith
  let A := one_positive a [lam 2,lam 3] (by simp; constructor <;> linarith) (by simp; linarith)
  let B := one_positive b [lam 4] (by simpa using (show lam 4 ≤ 0 by linarith)) (by simpa using btail)
  apply (couple A B (p := lam 0) aq ha (by dsimp [b]; linarith) (by dsimp [b]; linarith)
    (by dsimp [b]; ring)).realizes
  simp only [factors_cons,factors_nil,mul_one,spectrum_five]; ring

def Sniep5Criterion (lam : Spec5) : Prop :=
  PerronCondition lam ∧ 0 ≤ trace5 lam ∧ 0 ≤ lam 0 + lam 2 + lam 3 ∧
    if trace5 lam = 0 then SpectorCondition lam
    else if lam 2 ≤ trace5 lam then True
    else SpectorCondition (shiftSpectrum lam (trace5 lam / 5)) ∨
      BranchRCondition lam ∨ BranchCCondition lam

theorem IsOrdered5.shift {lam : Spec5} (ho : IsOrdered5 lam) (u : ℝ) :
    IsOrdered5 (shiftSpectrum lam u) :=
  ⟨sub_le_sub_right ho.1 _, sub_le_sub_right ho.2.1 _,
    sub_le_sub_right ho.2.2.1 _, sub_le_sub_right ho.2.2.2 _⟩

theorem RealizableSpec5.shift_add {lam : Spec5} {u : ℝ}
    (hr : RealizableSpec5 (shiftSpectrum lam u)) (hu : 0 ≤ u) : RealizableSpec5 lam := by
  obtain ⟨M, hm, hs⟩ := hr
  have back : shiftSpectrum (shiftSpectrum lam u) (-u) = lam := by funext i; simp [shiftSpectrum]
  refine ⟨M - (-u) • 1, ⟨hm.1.sub (Matrix.isSymm_one.smul _), ?_⟩,
    back ▸ shiftSpectrum_charpoly hs (-u)⟩
  intro i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, neg_mul, sub_neg_eq_add]
  exact add_nonneg (hm.2 ..) (mul_nonneg hu (by by_cases he : i=j <;> simp [Matrix.one_apply,he]))

private theorem cycle_smul {M : Matrix (Fin 5) (Fin 5) ℝ} {c : ℝ} (hc : 0 < c)
    (h : ZeroPatternC M) : ZeroPatternC (c • M) := by
  obtain ⟨σ,hσ⟩ := h
  refine ⟨σ,fun i j => ?_⟩
  specialize hσ i j
  dsimp only [Matrix.smul_apply, smul_eq_mul]
  split at hσ
  · simp [hσ]
  · exact mul_pos hc hσ
  · exact mul_nonneg hc.le hσ

private theorem strict_necessity {lam : Spec5} (hr : RealizableSpec5 lam) (ho : IsOrdered5 lam)
    (hl : StrictLowTrace lam) :
    SpectorCondition (shiftSpectrum lam (trace5 lam / 5)) ∨
      BranchRCondition lam ∨ BranchCCondition lam := by
  obtain ⟨u,hu,hs,hmax⟩ := maximal_shift hr ho hl
  rcases hu.2.eq_or_lt with he|hlt
  · subst u
    apply Or.inl
    apply (spector_zero_trace_iff _ (ho.shift _) (hs.perron (ho.shift _)) ?_).mp hs
    rw [trace5_shiftSpectrum]; ring
  obtain ⟨hpos,hext,hU,hne,⟨A,hA,hν⟩,scale⟩ :=
    maximal_shift_normalization ho hl hu.1 hlt hs hmax
  rcases loewy_mcdonald_2004_thm4 A _ hA hν hU hne with hh|hc
  · exact (zeroPatternH_not_extreme hA hh hν hU.2.1 hU.2.2.2 hne).elim
  obtain ⟨hm,hsp⟩ := scale A hA hν
  exact Or.inr (cycle5_extreme_necessity ho (hr.perron ho) hl hu.1 hlt hext
    (cycle_smul hpos hc) hm hsp)

theorem sniep5_global_criterion (lam : Spec5) (horder : IsOrdered5 lam) :
    RealizableSpec5 lam ↔ Sniep5Criterion lam := by
  constructor
  · intro hr
    obtain ⟨A,hA,hs⟩ := hr
    have hr : RealizableSpec5 lam := ⟨A,hA,hs⟩
    have hp := hr.perron horder
    have ht : 0 ≤ trace5 lam := hs.trace_eq ▸ Finset.sum_nonneg (fun i _ => hA.2 i i)
    have hm := mcdonald_neumann_ineq A lam hA hs horder
    rw [hs.trace_eq,trace5_eq] at hm
    refine ⟨hp,ht,by linarith,?_⟩
    split_ifs with hz hout
    · exact (spector_zero_trace_iff _ horder hp hz).mp hr
    · exact strict_necessity hr horder ⟨lt_of_le_of_ne ht (Ne.symm hz),lt_of_not_ge hout⟩
  · rintro ⟨hp,ht,hm,h⟩
    split_ifs at h with hz hout
    · exact (spector_zero_trace_iff _ horder hp hz).mpr h
    · exact outer_sufficiency horder hp hm (lt_of_le_of_ne ht (Ne.symm hz)) hout
    · rcases h with hZ|hR|hC
      · exact ((spector_zero_trace_iff _ (horder.shift _) hZ.2.1 hZ.1).mpr hZ).shift_add (by positivity)
      · exact hR.realizable horder hp ⟨lt_of_le_of_ne ht (Ne.symm hz),lt_of_not_ge hout⟩
      · exact hC.realizable

theorem sniep5_global_criterion_with_finite_bounds (lam : Spec5) (horder : IsOrdered5 lam) :
    (RealizableSpec5 lam ↔ Sniep5Criterion lam) ∧
    (0 ≤ trace5 lam → ∀ swapPositive swapNegative : Bool,
      BranchR.SignCells43 (trace5 lam) (BranchR.AssignmentSignTest lam swapPositive swapNegative) ∧
      BranchR.Sampling43 (trace5 lam) (BranchR.AssignmentSignTest lam swapPositive swapNegative)) ∧
    (0 < trace5 lam → {p : ℝ × ℝ | AdmissiblePair lam p.1 p.2}.Finite ∧
      {p : ℝ × ℝ | AdmissiblePair lam p.1 p.2}.ncard ≤ 144) :=
  ⟨sniep5_global_criterion lam horder, branchR_criterion_cells_43 lam, admissible_pairs_finite_le_144 lam⟩

end
end Sniep5
