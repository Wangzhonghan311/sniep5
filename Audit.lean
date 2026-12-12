module

public import Solution

/-!
Standalone referee verification entry point for SNIEP_5.
Checks definitional alignment of the top-level specification, summarizes the
criterion and finite bounds, and prints all axioms used by the main theorems
and internal proofs of the three classical pillars.
-/

open Sniep5 Matrix Polynomial

-- 1. Definitional check (LHS): RealizableSpec5 matches Mathlib's matrix spectrum definition verbatim.
public theorem Sniep5.Audit.realizableSpec5_eq (lam : Fin 5 → ℝ) :
    RealizableSpec5 lam =
      (∃ A : Matrix (Fin 5) (Fin 5) ℝ,
        A.IsSymm ∧ (∀ i j, 0 ≤ A i j) ∧ A.charpoly = ∏ i : Fin 5, (X - C (lam i))) := by
  simp only [RealizableSpec5, IsSymmNonneg5, HasSpectrum5, spectrumPolynomial, and_assoc]

-- 2. Main criterion & finite bounds (RHS) and internal classical pillar signatures.
#check (Sniep5.Sniep5Criterion : Spec5 → Prop)
#check Sniep5.sniep5_global_criterion
#check Sniep5.sniep5_global_criterion_with_finite_bounds
#check Sniep5.Palomar.reflection_cells_43
#check Sniep5.mcdonald_neumann_ineq_proved
#check Sniep5.spector_zero_trace_iff_proved
#check Sniep5.loewy_mcdonald_2004_thm4_proved

-- 3. Kernel axiom audit of this file's theorem, the original theorems, and the registry proofs.
#print axioms Sniep5.Audit.realizableSpec5_eq
#print axioms Sniep5.sniep5_global_criterion
#print axioms Sniep5.sniep5_global_criterion_with_finite_bounds
#print axioms Sniep5.mcdonald_neumann_ineq_proved
#print axioms Sniep5.spector_zero_trace_iff_proved
#print axioms Sniep5.loewy_mcdonald_2004_thm4_proved
#print axioms Sniep5.Palomar.sniep5_global_criterion
#print axioms Sniep5.Palomar.sniep5_global_criterion_with_finite_bounds
#print axioms Sniep5.Palomar.reflection_cells_43
#print axioms Sniep5.Palomar.mcdonald_neumann_ineq_proved
#print axioms Sniep5.Palomar.spector_zero_trace_iff_proved
#print axioms Sniep5.Palomar.loewy_mcdonald_2004_thm4_proved
