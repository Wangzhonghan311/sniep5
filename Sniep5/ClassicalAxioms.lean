module

public import Sniep5.Spectrum
public import Sniep5.McDonaldNeumann
public import Sniep5.SpectorZeroTrace
public import Sniep5.LoewyMcDonald

@[expose] public section

namespace Sniep5

/-- McDonald–Neumann, “The Soules approach to the inverse eigenvalue problem for
nonnegative symmetric matrices of order n ≤ 5,” Contemp. Math. 259 (2000),
387–407, Lemma 4.1, doi:10.1090/conm/259/04110 (irreducible case).
The extension to reducible matrices is stated in Loewy–McDonald, LAA 393 (2004),
275–298, Lemma 1 and Remark 1. The proof here uses an entrywise positive
perturbation and applies to every symmetric nonnegative realization. -/
theorem mcdonald_neumann_ineq (A : Matrix (Fin 5) (Fin 5) ℝ) (lam : Spec5)
    (hA : IsSymmNonneg5 A) (hspec : HasSpectrum5 A lam) (horder : IsOrdered5 lam) :
    lam 1 + lam 4 ≤ A.trace :=
  mcdonald_neumann_ineq_proved A lam hA hspec horder

/-- O. Spector, “A characterization of trace zero symmetric nonnegative 5×5
matrices,” LAA 434 (2011), 1000–1017, Theorem 3 (p. 1003),
doi:10.1016/j.laa.2010.10.006, arXiv:0903.5519. The ordered eigenvalues
satisfy the Perron bound and have sum zero. We use the weak inequalities on
the cube sum and λ₂ + λ₅, as in manuscript §2. -/
theorem spector_zero_trace_iff (lam : Spec5)
    (horder : IsOrdered5 lam) (hperron : PerronCondition lam) (htrace : trace5 lam = 0) :
    RealizableSpec5 lam ↔ SpectorCondition lam :=
  spector_zero_trace_iff_proved lam horder hperron htrace

/-- R. Loewy and J. J. McDonald, “The symmetric nonnegative inverse eigenvalue
problem for 5×5 matrices,” LAA 393 (2004), 275–298, §6, Theorem 4,
doi:10.1016/j.laa.2003.10.018. As in manuscript §§2–3, the spectrum is
normalized, ordered, in U₁, and admits no positive common downward shift.
The theorem classifies every symmetric nonnegative realization of such a
spectrum. Irreducibility in U₁ is a consequence of these hypotheses (Remark 3
of the same paper). -/
theorem loewy_mcdonald_2004_thm4 (A : Matrix (Fin 5) (Fin 5) ℝ) (lam : Spec5)
    (hA : IsSymmNonneg5 A) (hspec : HasSpectrum5 A lam) (hU1 : InU1 lam)
    (hextreme : IsExtremeSpectrum5 lam) :
    ZeroPatternH A ∨ ZeroPatternC A :=
  loewy_mcdonald_2004_thm4_proved A lam hA hspec hU1 hextreme

end Sniep5
