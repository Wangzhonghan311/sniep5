module

public import Sniep5.GlobalCriterion

public section

/-! Proofs of the six statements in `Challenge.lean`. -/

namespace Sniep5.Palomar

open Set

theorem reflection_cells_43 (lam : Spec5) (ht : 0 ≤ trace5 lam) (sp sn : Bool) :
    ReflectionCells43 lam sp sn := by
  let mu := if sp then lam 2 else lam 1
  let beta := if sp then lam 1 else lam 2
  let q := -(if sn then lam 4 else lam 3)
  let k := -(if sn then lam 3 else lam 4)
  have polys : AssignmentPolys lam sp sn = BranchR.signPolys (lam 0) mu beta q k (trace5 lam) := rfl
  obtain ⟨hpart, hshape⟩ := BranchR.cells_spec (lam 0) mu beta q k _ ht
  refine ⟨_, BranchR.cells_length_le _ _ _ _ _ _, hpart, ?_,
    BranchR.representative_sampling_43 _ _ _ _ _ _ ht⟩
  intro I hI
  constructor
  · rcases hshape I hI with h | ⟨l, u, he, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨l, u, he⟩
  · intro r hr s hs
    refine ⟨BranchR.cells_signTest_invariant _ _ _ _ _ _ ht hI hr hs, ?_⟩
    rw [polys]
    exact fun _ hp => BranchR.cells_sign_invariant _ _ _ _ _ _ ht hI hr hs hp

theorem sniep5_global_criterion (lam : Spec5) (horder : IsOrdered5 lam) :
    RealizableSpec5 lam ↔ Sniep5Criterion lam :=
  Sniep5.sniep5_global_criterion lam horder

theorem sniep5_global_criterion_with_finite_bounds (lam : Spec5) (horder : IsOrdered5 lam) :
    (RealizableSpec5 lam ↔ Sniep5Criterion lam) ∧
    (0 ≤ trace5 lam → ∀ sp sn : Bool, ReflectionCells43 lam sp sn) ∧
    (0 < trace5 lam → {p : ℝ × ℝ | AdmissiblePair lam p.1 p.2}.Finite ∧
      {p : ℝ × ℝ | AdmissiblePair lam p.1 p.2}.ncard ≤ 144) :=
  ⟨Sniep5.sniep5_global_criterion lam horder, reflection_cells_43 lam,
    Sniep5.admissible_pairs_finite_le_144 lam⟩

theorem mcdonald_neumann_ineq_proved (A : Matrix (Fin 5) (Fin 5) ℝ) (lam : Spec5)
    (hA : IsSymmNonneg5 A) (hspec : HasSpectrum5 A lam) (horder : IsOrdered5 lam) :
    lam 1 + lam 4 ≤ A.trace :=
  Sniep5.mcdonald_neumann_ineq_proved A lam hA hspec horder

theorem spector_zero_trace_iff_proved (lam : Spec5)
    (horder : IsOrdered5 lam) (hperron : PerronCondition lam) (htrace : trace5 lam = 0) :
    RealizableSpec5 lam ↔ SpectorCondition lam :=
  Sniep5.spector_zero_trace_iff_proved lam horder hperron htrace

theorem loewy_mcdonald_2004_thm4_proved (A : Matrix (Fin 5) (Fin 5) ℝ) (lam : Spec5)
    (hA : IsSymmNonneg5 A) (hspec : HasSpectrum5 A lam) (hU1 : InU1 lam)
    (hextreme : IsExtremeSpectrum5 lam) :
    ZeroPatternH A ∨ ZeroPatternC A :=
  Sniep5.loewy_mcdonald_2004_thm4_proved A lam hA hspec hU1 hextreme

end Sniep5.Palomar
