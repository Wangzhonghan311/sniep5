module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# The symmetric nonnegative inverse eigenvalue problem in dimension five

Theorem 1.1 of Zhonghan Wang's preprint specifies when an ordered real five-tuple is
the spectrum of a real symmetric, entrywise nonnegative matrix. Ordering allows ties
and the characteristic polynomial retains multiplicities. Lean indices start at zero.

Apply the Perron, nonnegative trace, and McDonald–Neumann tests first. At trace
zero, use Spector's criterion, including the zero tuple. At positive trace, the
initial tests suffice if the third eigenvalue is at most the trace. Otherwise
test the trace-zero shift Z, the four reflection assignments R, and the
non-reflection equations and guards C. The bounds count cells or samples per R
assignment and distinct admissible real pairs in C.

<https://doi.org/10.5281/zenodo.25075851>
-/

namespace Sniep5

open Polynomial Set
open scoped BigOperators

/-- The five real entries of a spectrum, with index 0 denoting the first entry. -/
abbrev Spec5 := Fin 5 → ℝ
/-- The manuscript lists the eigenvalues in decreasing order, allowing ties. -/
def IsOrdered5 (lam : Spec5) : Prop :=
  lam 1 ≤ lam 0 ∧ lam 2 ≤ lam 1 ∧ lam 3 ≤ lam 2 ∧ lam 4 ≤ lam 3
/-- Symmetric and entrywise nonnegative. -/
def IsSymmNonneg5 (A : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  A.IsSymm ∧ ∀ i j, 0 ≤ A i j
/-- The monic polynomial of a five-tuple, with all multiplicities retained. -/
noncomputable def spectrumPolynomial (lam : Spec5) : ℝ[X] :=
  ∏ i, (X - C (lam i))
/-- The prescribed five roots, with multiplicities, give the matrix characteristic polynomial. -/
def HasSpectrum5 (A : Matrix (Fin 5) (Fin 5) ℝ) (lam : Spec5) : Prop :=
  A.charpoly = spectrumPolynomial lam
/-- Membership in the manuscript's set of realizable lists, allowing permutations. -/
def RealizableSpec5 (lam : Spec5) : Prop :=
  ∃ A : Matrix (Fin 5) (Fin 5) ℝ, IsSymmNonneg5 A ∧ HasSpectrum5 A lam
/-- The sum of the five prescribed eigenvalues. -/
noncomputable def trace5 (lam : Spec5) : ℝ := ∑ i, lam i
/-- The Perron inequalities of Step 1, for an ordered tuple. -/
def PerronCondition (lam : Spec5) : Prop :=
  0 ≤ lam 0 ∧ -lam 4 ≤ lam 0
/-- Step 4's trace range. Ordering and the Step 1 tests are separate conditions. -/
def StrictLowTrace (lam : Spec5) : Prop :=
  0 < trace5 lam ∧ trace5 lam < lam 2
/-- The simplex with vertices c, d, e, i, l with the faces opposite i and c
removed. The inequalities express the barycentric coordinates of Lemma 3.1. -/
def InU1 (lam : Spec5) : Prop :=
  lam 0 = 1 ∧ IsOrdered5 lam ∧ -1 ≤ lam 4 ∧ StrictLowTrace lam
/-- A common shift of all five entries. A positive value shifts downward. -/
def shiftSpectrum (lam : Spec5) (u : ℝ) : Spec5 :=
  fun i => lam i - u
/-- Symmetric extremality in the common downward shift direction. -/
def IsExtremeSpectrum5 (lam : Spec5) : Prop :=
  RealizableSpec5 lam ∧ ∀ u : ℝ, 0 < u → ¬ RealizableSpec5 (shiftSpectrum lam u)
/-- The trace-zero test in Step 2, also used on the shifted list in Step 4.Z. -/
def SpectorCondition (lam : Spec5) : Prop :=
  trace5 lam = 0 ∧ PerronCondition lam ∧ lam 1 + lam 4 ≤ 0 ∧ 0 ≤ ∑ i, lam i ^ 3

/-- The allowed constraints on one matrix entry in an extreme support pattern. -/
inductive PatternEntry
  | zero | positive | nonnegative
/-- The entry conditions hold after one simultaneous permutation of rows and columns. -/
def matchesPattern (A : Matrix (Fin 5) (Fin 5) ℝ)
    (pattern : Matrix (Fin 5) (Fin 5) PatternEntry) : Prop :=
  ∃ σ : Equiv.Perm (Fin 5), ∀ i j, match pattern i j with
    | .zero => A (σ i) (σ j) = 0
    | .positive => 0 < A (σ i) (σ j)
    | .nonnegative => 0 ≤ A (σ i) (σ j)
/-- The house pattern of §2, up to simultaneous permutation. -/
def ZeroPatternH (A : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  matchesPattern A
    !![.positive, .positive, .positive, .zero, .zero;
       .positive, .zero, .zero, .positive, .positive;
       .positive, .zero, .positive, .zero, .positive;
       .zero, .positive, .zero, .nonnegative, .positive;
       .zero, .positive, .positive, .positive, .zero]
/-- The cycle pattern of §2, including its specified diagonal entries,
up to simultaneous permutation. -/
def ZeroPatternC (A : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  matchesPattern A
    !![.positive, .positive, .positive, .zero, .zero;
       .positive, .nonnegative, .zero, .zero, .positive;
       .positive, .zero, .zero, .positive, .zero;
       .zero, .zero, .positive, .nonnegative, .positive;
       .zero, .positive, .zero, .positive, .nonnegative]

namespace BranchR
/-- The reflection test's affine numerator in the diagonal variable, evaluated at e = 0. -/
def Y (rho mu beta q k tau r : ℝ) : ℝ :=
  let d := q - mu
  k * (rho + beta) - rho * beta - mu * q + tau * d + 2 * (tau - d) * r - 4 * r^2
/-- The coefficient of e in the reflection numerator and of e² in the residual. -/
def Ar (mu q r : ℝ) : ℝ := 2 * (r + (q - mu))
/-- The quadratic reflection residual in the diagonal variable e. -/
def F (rho mu beta q k tau r e : ℝ) : ℝ :=
  let d := q - mu
  let y := Y rho mu beta q k tau r
  let A := Ar mu q r
  A*e^2 + (y + A*(tau - 4*r - d))*e +
    (-(2*r+d)*y - (tau-2*r)*mu*q + rho*beta*k)
/-- The sign conditions of the reflection test at a fixed value of r. -/
def SignTest (rho mu beta q k tau r : ℝ) : Prop :=
  let y := Y rho mu beta q k tau r
  let a := Ar mu q r
  let b := y + a * (tau - 4 * r - (q - mu))
  let c := F rho mu beta q k tau r 0
  let upper := F rho mu beta q k tau r r
  let disc := b ^ 2 - 4 * a * c
  0 ≤ r ∧ 2 * r ≤ tau ∧ 0 ≤ y + a * r ∧
    ((0 ≤ y ∧ (0 ≤ c ∨ 0 ≤ upper) ∧
        (c ≤ 0 ∨ upper ≤ 0 ∨ (b ≤ 0 ∧ 0 ≤ b + 2 * a * r ∧ 0 ≤ disc))) ∨
     (y < 0 ∧
        (upper ≤ 0 ∨ (b - 2 * y ≤ 0 ∧ 0 ≤ b + 2 * a * r ∧ 0 ≤ disc))))

end BranchR
/-- At least one of the four odd/even assignments passes the univariate test.
The input is understood to have passed Step 1 and to be in Step 4. -/
def BranchRCondition (lam : Spec5) : Prop :=
  ∃ (swapPositive swapNegative : Bool) (r : ℝ),
    let mu := if swapPositive then lam 2 else lam 1
    let beta := if swapPositive then lam 1 else lam 2
    let q := -(if swapNegative then lam 4 else lam 3)
    let k := -(if swapNegative then lam 3 else lam 4)
    BranchR.SignTest (lam 0) mu beta q k (trace5 lam) r

/-- The k-th elementary symmetric coefficient of a spectrum, for k ≤ 5. -/
noncomputable def spectrumCoeff (lam : Spec5) (k : ℕ) : ℝ :=
  (-1) ^ k * (spectrumPolynomial lam).coeff (5 - k)

namespace Projection

section
variable {R : Type*} [CommRing R]

/-- The linear denominator 6j + t of the non-reflection parametrization. -/
def D0 (j t : R) : R := 6 * j + t
/-- The common scale 4D₀ for the cleared non-reflection equations. -/
def G0 (j t : R) : R := 4 * D0 j t
/-- The auxiliary linear form j + t/2, with half supplied as a coefficient. -/
def v0 (half j t : R) : R := j + t * half
/-- The cleared spectral numerator for the squared diagonal parameter. -/
def Zn (half j t e2 e3 : R) : R := 4 * t * j * v0 half j t - 2 * t^3 + 8*t*e2 - 12*e3
/-- The cleared numerator corresponding to t² minus that squared parameter. -/
def pn (half j t e2 e3 : R) : R := t^2 * D0 j t - Zn half j t e2 e3
/-- The cleared numerator corresponding to 4j² minus that squared parameter. -/
def Nn (half j t e2 e3 : R) : R := 4*j^2 * D0 j t - Zn half j t e2 e3
/-- The cleared edge-product parameter obtained from the second spectral coefficient. -/
def Bn (half third j t e2 e3 : R) : R :=
  (pn half j t e2 e3 - G0 j t * e2 - 2 * G0 j t * j * v0 half j t) * third
/-- The cleared expression obtained from the fourth spectral coefficient. -/
def Xn (half third j t e2 e3 e4 : R) : R :=
  let B := Bn half third j t e2 e3
  let G := G0 j t
  let v := v0 half j t
  (B + G*j*v)^2 - Zn half j t e2 e3 * G * v^2 - pn half j t e2 e3 * B + B^2 - e4*G^2
/-- The cleared product (B + N)(BN + X) used in the final guard and equations. -/
def dn (half third j t e2 e3 e4 : R) : R :=
  let B := Bn half third j t e2 e3
  let N := Nn half j t e2 e3
  (B + N) * (B*N + Xn half third j t e2 e3 e4)
/-- The cleared auxiliary numerator d + 2B(X − N²) used in the final guard. -/
def Jn (half third j t e2 e3 e4 : R) : R :=
  dn half third j t e2 e3 e4 + 2 * Bn half third j t e2 e3 *
    (Xn half third j t e2 e3 e4 - Nn half j t e2 e3 ^ 2)
/-- The first cleared non-reflection equation, incorporating the fifth spectral coefficient. -/
def Hn (half third j t e2 e3 e4 e5 : R) : R :=
  let G := G0 j t
  let Z := Zn half j t e2 e3
  let N := Nn half j t e2 e3
  let B := Bn half third j t e2 e3
  t*N*(e5*G^2 - B*t*(B+N))*G - 4*B*Z*(Xn half third j t e2 e3 e4 - N^2) -
    dn half third j t e2 e3 e4 * (t*j*G + 2*Z)
/-- The second cleared non-reflection equation, relating the auxiliary numerators. -/
def Kn (half third j t e2 e3 e4 : R) : R :=
  pn half j t e2 e3 * Jn half third j t e2 e3 e4 ^ 2 -
    2 * Bn half third j t e2 e3 * Xn half third j t e2 e3 e4 * t^2 *
      dn half third j t e2 e3 e4 * G0 j t

end
end Projection

namespace BranchC
/-- The two cleared equations and seven strict guards at a fixed (u,j). -/
def PolynomialTest (t e2 e3 e4 e5 j : ℝ) : Prop :=
  let half : ℝ := 1 / 2
  let third : ℝ := 1 / 3
  let z := Projection.Zn half j t e2 e3
  let p := Projection.pn half j t e2 e3
  let n := Projection.Nn half j t e2 e3
  let b := Projection.Bn half third j t e2 e3
  let x := Projection.Xn half third j t e2 e3 e4
  let d := Projection.dn half third j t e2 e3 e4
  let J := Projection.Jn half third j t e2 e3 e4
  Projection.Hn half third j t e2 e3 e4 e5 = 0 ∧
    Projection.Kn half third j t e2 e3 e4 = 0 ∧
    0 < j ∧ 0 < z ∧ 0 < p ∧ 0 < n ∧ 0 < b - n ∧ 0 < x ∧
    0 < t ^ 2 * d * Projection.G0 j t - 2 * p * J

end BranchC

/-- The non-reflection test on a common shift with strictly positive remaining trace. -/
def BranchCCondition (lam : Spec5) : Prop :=
  ∃ u j : ℝ, 0 ≤ u ∧ u < trace5 lam / 5 ∧
    let shifted := shiftSpectrum lam u
    BranchC.PolynomialTest (trace5 lam - 5 * u) (spectrumCoeff shifted 2)
      (spectrumCoeff shifted 3) (spectrumCoeff shifted 4) (spectrumCoeff shifted 5) j

namespace BranchR
/-- A list partition into nonempty, pairwise disjoint cells. -/
structure CellPartition (cells : List (Set ℝ)) (domain : Set ℝ) : Prop where
  nonempty : ∀ I ∈ cells, I.Nonempty
  disjoint : cells.Pairwise Disjoint
  cover : (⋃ I ∈ cells, I) = domain
/-- A partition of the search interval with at most 43 cells on which the test is constant. -/
def SignCells43 (tau : ℝ) (test : ℝ → Prop) : Prop :=
  ∃ cs : List (Set ℝ), cs.length ≤ 43 ∧ CellPartition cs (Icc 0 (tau / 2)) ∧
    ∀ I ∈ cs, ∀ r₁ ∈ I, ∀ r₂ ∈ I, test r₁ ↔ test r₂
/-- At most 43 samples in the closed search interval suffice to decide existence. -/
def Sampling43 (tau : ℝ) (test : ℝ → Prop) : Prop :=
  ∃ samples : Finset ℝ, samples.card ≤ 43 ∧
    (∀ r ∈ samples, r ∈ Icc 0 (tau / 2)) ∧
    ((∃ r : ℝ, test r) ↔ ∃ r ∈ samples, test r)
/-- The sign test for one of the four assignments in `BranchRCondition`. -/
def AssignmentSignTest (lam : Spec5) (swapPositive swapNegative : Bool) (r : ℝ) : Prop :=
  let mu := if swapPositive then lam 2 else lam 1
  let beta := if swapPositive then lam 1 else lam 2
  let q := -(if swapNegative then lam 4 else lam 3)
  let k := -(if swapNegative then lam 3 else lam 4)
  SignTest (lam 0) mu beta q k (trace5 lam) r

end BranchR
/-- A shift and positive cycle parameter satisfying both cleared equations and all guards. -/
def AdmissiblePair (lam : Spec5) (u j : ℝ) : Prop :=
  0 ≤ u ∧ u < trace5 lam/5 ∧ 0 < j ∧
    BranchC.PolynomialTest (trace5 lam-5*u) (spectrumCoeff (shiftSpectrum lam u) 2)
      (spectrumCoeff (shiftSpectrum lam u) 3) (spectrumCoeff (shiftSpectrum lam u) 4)
      (spectrumCoeff (shiftSpectrum lam u) 5) j
/-- The global criterion, with the initial tests applied before any acceptance branch. -/
def Sniep5Criterion (lam : Spec5) : Prop :=
  PerronCondition lam ∧ 0 ≤ trace5 lam ∧ 0 ≤ lam 0 + lam 2 + lam 3 ∧
    if trace5 lam = 0 then SpectorCondition lam
    else if lam 2 ≤ trace5 lam then True
    else SpectorCondition (shiftSpectrum lam (trace5 lam / 5)) ∨
      BranchRCondition lam ∨ BranchCCondition lam

namespace Palomar
-- The five theorem bodies below are the deliberate Comparator placeholders.
set_option warn.sorry false
/-- Theorem 1.1. The global algebraic tests are necessary and sufficient for realization. -/
theorem sniep5_global_criterion (lam : Spec5) (horder : IsOrdered5 lam) :
    RealizableSpec5 lam ↔ Sniep5Criterion lam := by sorry

/-- The equivalence with both finite bounds: 43 cells and samples per R assignment and
144 distinct admissible C pairs. -/
theorem sniep5_global_criterion_with_finite_bounds (lam : Spec5) (horder : IsOrdered5 lam) :
    (RealizableSpec5 lam ↔ Sniep5Criterion lam) ∧
    (0 ≤ trace5 lam → ∀ swapPositive swapNegative : Bool,
      BranchR.SignCells43 (trace5 lam) (BranchR.AssignmentSignTest lam swapPositive swapNegative) ∧
      BranchR.Sampling43 (trace5 lam) (BranchR.AssignmentSignTest lam swapPositive swapNegative)) ∧
    (0 < trace5 lam → {p : ℝ × ℝ | AdmissiblePair lam p.1 p.2}.Finite ∧
      {p : ℝ × ℝ | AdmissiblePair lam p.1 p.2}.ncard ≤ 144) := by sorry

/-- McDonald–Neumann's inequality, including reducible realizations: the sum of the second
and smallest eigenvalues is at most the trace. -/
theorem mcdonald_neumann_ineq_proved (A : Matrix (Fin 5) (Fin 5) ℝ) (lam : Spec5)
    (hA : IsSymmNonneg5 A) (hspec : HasSpectrum5 A lam) (horder : IsOrdered5 lam) :
    lam 1 + lam 4 ≤ A.trace := by sorry

/-- Spector's trace-zero equivalence for an ordered tuple satisfying the Perron inequalities. -/
theorem spector_zero_trace_iff_proved (lam : Spec5)
    (horder : IsOrdered5 lam) (hperron : PerronCondition lam) (htrace : trace5 lam = 0) :
    RealizableSpec5 lam ↔ SpectorCondition lam := by sorry

/-- Loewy–McDonald (2004), Theorem 4. Every realization of a normalized extreme spectrum
in the specified region has one of the two displayed support patterns. -/
theorem loewy_mcdonald_2004_thm4_proved (A : Matrix (Fin 5) (Fin 5) ℝ) (lam : Spec5)
    (hA : IsSymmNonneg5 A) (hspec : HasSpectrum5 A lam) (hU1 : InU1 lam)
    (hextreme : IsExtremeSpectrum5 lam) :
    ZeroPatternH A ∨ ZeroPatternC A := by sorry

end Palomar
end Sniep5
