module

public import Sniep5.GlobalCriterion

public section

/-! Proofs of the five statements in `Challenge.lean`. -/

namespace Sniep5.Palomar

open Set

theorem sniep5_global_criterion (lam : Spec5) (horder : IsOrdered5 lam) :
    RealizableSpec5 lam ↔ Sniep5Criterion lam :=
  Sniep5.sniep5_global_criterion lam horder

theorem sniep5_global_criterion_with_finite_bounds (lam : Spec5) (horder : IsOrdered5 lam) :
    (RealizableSpec5 lam ↔ Sniep5Criterion lam) ∧
    (0 ≤ trace5 lam → ∀ swapPositive swapNegative : Bool,
      BranchR.SignCells43 (trace5 lam) (BranchR.AssignmentSignTest lam swapPositive swapNegative) ∧
      BranchR.Sampling43 (trace5 lam) (BranchR.AssignmentSignTest lam swapPositive swapNegative)) ∧
    (0 < trace5 lam → {p : ℝ × ℝ | AdmissiblePair lam p.1 p.2}.Finite ∧
      {p : ℝ × ℝ | AdmissiblePair lam p.1 p.2}.ncard ≤ 144) :=
  Sniep5.sniep5_global_criterion_with_finite_bounds lam horder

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
