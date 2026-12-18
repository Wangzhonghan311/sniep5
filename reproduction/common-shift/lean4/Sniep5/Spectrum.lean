module

public import Sniep5.BranchRSufficiency
public import Sniep5.ProjectionMod7
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace Sniep5

open Polynomial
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

def HasSpectrum5 (A : Matrix (Fin 5) (Fin 5) ℝ) (lam : Spec5) : Prop :=
  A.charpoly = spectrumPolynomial lam

/-- Membership in the manuscript's set of realizable lists, allowing permutations. -/
def RealizableSpec5 (lam : Spec5) : Prop :=
  ∃ A : Matrix (Fin 5) (Fin 5) ℝ, IsSymmNonneg5 A ∧ HasSpectrum5 A lam

def Realizable5 (l1 l2 l3 l4 l5 : ℝ) : Prop :=
  RealizableSpec5 ![l1, l2, l3, l4, l5]

noncomputable def trace5 (lam : Spec5) : ℝ := ∑ i, lam i

theorem trace5_eq (lam : Spec5) :
    trace5 lam = lam 0 + lam 1 + lam 2 + lam 3 + lam 4 := by
  simp [trace5, Fin.sum_univ_succ, add_assoc]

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

inductive PatternEntry
  | zero | positive | nonnegative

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

/-! The trace and barycentric identities used to apply the classical inputs. -/

theorem spectrumPolynomial_coeff_four (lam : Spec5) :
    (spectrumPolynomial lam).coeff 4 = -trace5 lam := by
  simpa [spectrumPolynomial, trace5] using
    prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin 5)) lam (by decide)

theorem HasSpectrum5.trace_eq {A : Matrix (Fin 5) (Fin 5) ℝ} {lam : Spec5}
    (hspec : HasSpectrum5 A lam) : A.trace = trace5 lam := by
  change A.charpoly = spectrumPolynomial lam at hspec
  rw [Matrix.trace_eq_neg_charpoly_coeff, hspec]
  change -(spectrumPolynomial lam).coeff 4 = _
  rw [spectrumPolynomial_coeff_four, neg_neg]

theorem inU1_iff_barycentric (lam : Spec5) :
    InU1 lam ↔
      ∃ c d e i l : ℝ, 0 < c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 < i ∧ 0 ≤ l ∧
        c + d + e + i + l = 1 ∧
        (c • ![1, 1, 1, -1, -1] + d • ![1, 1, 0, -1, -1] +
          e • ![1, 0, 0, 0, -1] + i • ![1, 1/2, 1/2, -1, -1] +
          l • ![1, 0, 0, -1/2, -1/2] : Spec5) = lam := by
  constructor
  · rintro ⟨h1, ⟨h12, h23, h34, h45⟩, h5, hs, h3⟩
    rw [trace5_eq, h1] at hs h3
    rw [h1] at h12
    obtain ⟨hc, hi, hd, he, hl, hsum, heq⟩ :=
      u1_barycentric (lam 1) (lam 2) (lam 3) (lam 4) h12 h23 h34 h45 hs h3
        (by linarith)
    refine ⟨_, _, _, _, _, hc, hd, he, hi, hl, hsum, heq.trans ?_⟩
    funext j
    fin_cases j <;> simp [h1]
  · rintro ⟨c, d, e, i, l, hc, hd, he, hi, hl, hsum, rfl⟩
    refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp [trace5_eq, Pi.add_apply, smul_eq_mul] <;> linarith

namespace BranchR

open Set

private theorem quadratic_between_zero (a b c lo hi : ℝ)
    (hmin : ∃ x ∈ Icc lo hi, a * x ^ 2 + b * x + c ≤ 0)
    (hmax : ∃ x ∈ Icc lo hi, 0 ≤ a * x ^ 2 + b * x + c) :
    ∃ x ∈ Icc lo hi, a * x ^ 2 + b * x + c = 0 := by
  let f (x : ℝ) := a * x ^ 2 + b * x + c
  have hf : Continuous f := (continuous_const.mul (continuous_id.pow 2)).add
    (continuous_const.mul continuous_id) |>.add continuous_const
  obtain ⟨x, hx, hfx⟩ := hmin
  obtain ⟨y, hy, hfy⟩ := hmax
  have hz : (0 : ℝ) ∈ uIcc (f x) (f y) :=
    (uIcc_of_le (hfx.trans hfy)).symm ▸ ⟨hfx, hfy⟩
  obtain ⟨z, hzxy, heq⟩ := intermediate_value_uIcc hf.continuousOn hz
  exact ⟨z, ⟨(le_min hx.1 hy.1).trans hzxy.1, hzxy.2.trans (max_le hx.2 hy.2)⟩, heq⟩

/-- A successful sign test supplies a root with strictly positive even coupling. -/
theorem SignTest.exists_root {rho mu beta q k tau r : ℝ}
    (hsum : tau = rho + mu + beta - q - k) (hkr : k ≤ rho)
    (hbeta : tau < beta) (hrb : beta < rho) (hk : 0 < k)
    (hs : SignTest rho mu beta q k tau r) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ r ∧
      0 < Y rho mu beta q k tau r + Ar mu q r * e ∧ F rho mu beta q k tau r e = 0 := by
  let y := Y rho mu beta q k tau r
  let a := Ar mu q r
  let b := y + a * (tau - 4 * r - (q - mu))
  let c := F rho mu beta q k tau r 0
  let f (x : ℝ) := a * x ^ 2 + b * x + c
  have hf (x : ℝ) : f x = F rho mu beta q k tau r x := by
    simp [f, b, c, F, a, y]
  obtain ⟨hr, hr2, hyr, hsign⟩ := hs
  change 0 ≤ y + a * r at hyr
  have ha : 0 < a := by dsimp [a, Ar]; linarith
  let left := -y / a
  have hleft : left ≤ r := (div_le_iff₀ ha).2 (by linarith)
  have hleftpos : 0 < f left := by
    rw [hf]
    have h := branchR_zero_coupling rho mu beta q k tau r hsum hkr hbeta hrb hk hr hr2
    exact h.1.symm ▸ h.2
  let vertex := -b / (2 * a)
  have hden : 0 < 2 * a := by positivity
  have hvright (hb : 0 ≤ b + 2 * a * r) : vertex ≤ r :=
    (div_le_iff₀ hden).2 (by linarith)
  have hvvalue (hd : 0 ≤ b ^ 2 - 4 * a * c) : f vertex ≤ 0 := by
    have h : f vertex = -(b ^ 2 - 4 * a * c) / (4 * a) := by
      dsimp [f, vertex]
      field_simp [ha.ne']
      ring
    rw [h]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (by positivity)
  have hroot : ∃ e ∈ Icc (max 0 left) r, f e = 0 := by
    rcases hsign with ⟨hy, hmax, hmin⟩ | ⟨hy, hmin⟩
    · have hl : max 0 left = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hy) ha.le)
      rw [hl]
      apply quadratic_between_zero
      · rcases hmin with hc | hu | ⟨hb, hbr, hd⟩
        · exact ⟨0, ⟨le_rfl, hr⟩, (by change f 0 ≤ 0; rwa [hf])⟩
        · exact ⟨r, ⟨hr, le_rfl⟩, (by change f r ≤ 0; rwa [hf])⟩
        · exact ⟨vertex, ⟨div_nonneg (neg_nonneg.mpr hb) hden.le, hvright hbr⟩, hvvalue hd⟩
      · rcases hmax with hc | hu
        · exact ⟨0, ⟨le_rfl, hr⟩, (by change 0 ≤ f 0; rwa [hf])⟩
        · exact ⟨r, ⟨hr, le_rfl⟩, (by change 0 ≤ f r; rwa [hf])⟩
    · have hl : 0 ≤ left := div_nonneg (neg_nonneg.mpr hy.le) ha.le
      rw [max_eq_right hl]
      apply quadratic_between_zero
      · rcases hmin with hu | ⟨hb, hbr, hd⟩
        · exact ⟨r, ⟨hleft, le_rfl⟩, (by change f r ≤ 0; rwa [hf])⟩
        · have hv : left ≤ vertex := by
            dsimp [left, vertex]
            apply (le_div_iff₀ hden).2
            rw [show -y / a * (2 * a) = -2 * y by field_simp]
            linarith
          exact ⟨vertex, ⟨hv, hvright hbr⟩, hvvalue hd⟩
      · exact ⟨left, ⟨le_rfl, hleft⟩, hleftpos.le⟩
  obtain ⟨e, he, heq⟩ := hroot
  have hle : left < e := lt_of_le_of_ne ((le_max_right 0 left).trans he.1) (by
    intro eq
    rw [eq, heq] at hleftpos
    exact (lt_irrefl 0) hleftpos)
  exact ⟨e, (le_max_left 0 left).trans he.1, he.2,
    by have := (div_lt_iff₀ ha).1 hle; linarith, (hf e).symm ▸ heq⟩

end BranchR

/-- The four sign tests feed the existing odd/even block reconstruction. -/
theorem BranchRCondition.realizable {lam : Spec5}
    (horder : IsOrdered5 lam) (hperron : PerronCondition lam)
    (hlow : StrictLowTrace lam) (hR : BranchRCondition lam) : RealizableSpec5 lam := by
  obtain ⟨h12, h23, h34, h45⟩ := horder
  obtain ⟨_, hperron⟩ := hperron
  obtain ⟨ht, h3⟩ := hlow
  obtain ⟨htop, _, hneg4, hneg5⟩ := strict_low_trace_signs
    (lam 0) (lam 1) (lam 2) (lam 3) (lam 4) (trace5 lam)
    h12 h23 h34 h45 (trace5_eq lam) (by linarith) h3 ht
  obtain ⟨sp, sn, r, hs⟩ := hR
  have build (mu beta q k : ℝ)
      (hsum : trace5 lam = lam 0 + mu + beta - q - k)
      (hmu : trace5 lam < mu) (hbeta : trace5 lam < beta)
      (hmuTop : mu < lam 0) (hbetaTop : beta < lam 0)
      (hq : 0 < q) (hk : 0 < k) (hqr : q ≤ lam 0) (hkr : k ≤ lam 0)
      (hpoly : (X - C (lam 0)) * (X - C mu) * (X - C beta) * (X + C q) * (X + C k) =
        spectrumPolynomial lam)
      (htest : BranchR.SignTest (lam 0) mu beta q k (trace5 lam) r) : RealizableSpec5 lam := by
    obtain ⟨e, he, her, hy, hf⟩ := htest.exists_root hsum hkr hbeta hbetaTop hk
    obtain ⟨_, _, _, _, _, hsymm, hnonneg, hchar⟩ := branchR_sufficiency
      (lam 0) mu beta q k (trace5 lam) r e hsum hmuTop hbetaTop hmu hbeta ht hq hk hkr hqr
        htest.1 htest.2.1 he her hy hf
    exact ⟨_, ⟨hsymm, hnonneg⟩, hchar.trans hpoly⟩
  cases sp <;> cases sn <;>
    simp at hs <;>
    refine build _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs <;>
    first
    | linarith [trace5_eq lam]
    | simp only [spectrumPolynomial, Fin.prod_univ_five, map_neg]; ring

namespace BranchC

/-- The cleared polynomial test supplies the rational reconstruction parameters. -/
theorem PolynomialTest.reconstruction {t e2 e3 e4 e5 j : ℝ} (ht : 0 < t)
    (input : PolynomialTest t e2 e3 e4 e5 j) :
    ∃ z p N B Y c0 : ℝ, Hypotheses t e2 e3 e4 e5 j z p N B Y c0 := by
  let D := Projection.D0 j t
  let G := Projection.G0 j t
  let zn := Projection.Zn (1 / 2) j t e2 e3
  let pn := Projection.pn (1 / 2) j t e2 e3
  let nn := Projection.Nn (1 / 2) j t e2 e3
  let bn := Projection.Bn (1 / 2) (1 / 3) j t e2 e3
  let xn := Projection.Xn (1 / 2) (1 / 3) j t e2 e3 e4
  let dn := Projection.dn (1 / 2) (1 / 3) j t e2 e3 e4
  let jn := Projection.Jn (1 / 2) (1 / 3) j t e2 e3 e4
  let z := zn / D
  let p := pn / G
  let N := nn / G
  let B := bn / G
  let Y := xn / G ^ 2
  obtain ⟨hH, hK, hj, hz, hp, hN, hBN, hY, hc⟩ := input
  change 0 < zn at hz
  change 0 < pn at hp
  change 0 < nn at hN
  change 0 < bn - nn at hBN
  change 0 < xn at hY
  change 0 < t ^ 2 * dn * G - 2 * pn * jn at hc
  have hD : 0 < D := by dsimp [D, Projection.D0]; positivity
  have hG : 0 < G := by change 0 < 4 * D; positivity
  have hzScale : zn = D * z := (mul_div_cancel₀ _ hD.ne').symm
  have hpScale : pn = G * p := (mul_div_cancel₀ _ hG.ne').symm
  have hnScale : nn = G * N := (mul_div_cancel₀ _ hG.ne').symm
  have hbScale : bn = G * B := (mul_div_cancel₀ _ hG.ne').symm
  have hxScale : xn = G ^ 2 * Y := (mul_div_cancel₀ _ (pow_ne_zero _ hG.ne')).symm
  have hdScale : dn = G ^ 3 * g B N Y := by
    change (bn + nn) * (bn * nn + xn) = _
    rw [hbScale, hnScale, hxScale, g]
    ring
  have hjScale : jn = G ^ 3 * J B N Y := by
    change dn + 2 * bn * (xn - nn ^ 2) = _
    rw [hdScale, hbScale, hnScale, hxScale, J]
    ring
  have hGdef : G = 4 * D := rfl
  have hzScale' : zn = G * z / 4 := by rw [hzScale, hGdef]; ring
  have hNp : 0 < N := div_pos hN hG
  have hYp : 0 < Y := div_pos hY (by positivity)
  have hBNp : 0 < B - N := by
    change 0 < bn / G - nn / G
    rw [← sub_div]
    exact div_pos hBN hG
  have hgp : 0 < g B N Y := by
    have hBp : 0 < B := by linarith
    unfold g
    positivity
  refine ⟨z, p, N, B, Y, center t p B N Y, ht, hj, div_pos hz hD, div_pos hp hG, hNp,
    hBNp, hYp, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · have hn : 0 < t ^ 2 * g B N Y - 2 * p * J B N Y := by
      rw [hdScale, hpScale, hjScale, show
        t ^ 2 * (G ^ 3 * g B N Y) * G - 2 * (G * p) * (G ^ 3 * J B N Y) =
          G ^ 4 * (t ^ 2 * g B N Y - 2 * p * J B N Y) by ring] at hc
      exact pos_of_mul_pos_right hc (by positivity)
    unfold center
    apply sub_pos.mpr
    apply (div_lt_iff₀ (mul_pos ht hgp)).2
    linarith only [hn, show t / 2 * (t * g B N Y) = t ^ 2 * g B N Y / 2 by ring]
  · apply mul_left_cancel₀ hG.ne'
    rw [← hnScale]
    change 4 * j ^ 2 * D - zn = _
    rw [hzScale, hGdef]
    ring
  · apply mul_left_cancel₀ hG.ne'
    rw [← hpScale]
    change t ^ 2 * D - zn = _
    rw [hzScale, hGdef]
    ring
  · have eq := hbScale
    change (pn - G * e2 - 2 * G * j * (j + t * (1 / 2))) * (1 / 3) = G * B at eq
    rw [hpScale] at eq
    apply mul_left_cancel₀ hG.ne'
    linear_combination -3 * eq
  · simpa only [zn, D, Projection.Zn, Projection.v0, Projection.D0, div_eq_mul_inv,
      one_mul] using hzScale
  · have eq := hxScale
    change (bn + G * j * (j + t * (1 / 2))) ^ 2 -
      zn * G * (j + t * (1 / 2)) ^ 2 - pn * bn + bn ^ 2 - e4 * G ^ 2 = _ at eq
    rw [hbScale, hpScale, hzScale'] at eq
    apply mul_left_cancel₀ (pow_ne_zero 2 hG.ne')
    linear_combination -eq
  · change t * nn * (e5 * G ^ 2 - bn * t * (bn + nn)) * G -
      4 * bn * zn * (xn - nn ^ 2) - dn * (t * j * G + 2 * zn) = 0 at hH
    rw [hnScale, hbScale, hzScale', hxScale, hdScale] at hH
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 4 hG.ne')
    unfold Hc
    linear_combination hH
  · change pn * jn ^ 2 - 2 * bn * xn * t ^ 2 * dn * G = 0 at hK
    rw [hpScale, hjScale, hbScale, hxScale, hdScale] at hK
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 7 hG.ne')
    unfold Kc
    linear_combination hK

end BranchC

theorem trace5_shiftSpectrum (lam : Spec5) (u : ℝ) :
    trace5 (shiftSpectrum lam u) = trace5 lam - 5 * u := by
  simp only [trace5_eq, shiftSpectrum]
  ring

theorem spectrumPolynomial_expanded (lam : Spec5) :
    spectrumPolynomial lam = X ^ 5 - C (trace5 lam) * X ^ 4 +
      C (spectrumCoeff lam 2) * X ^ 3 - C (spectrumCoeff lam 3) * X ^ 2 +
      C (spectrumCoeff lam 4) * X - C (spectrumCoeff lam 5) := by
  have hdeg : (spectrumPolynomial lam).natDegree = 5 := by
    unfold spectrumPolynomial
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hlead : (spectrumPolynomial lam).coeff 5 = 1 := by
    rw [← hdeg]
    exact monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  conv_lhs => rw [(spectrumPolynomial lam).as_sum_range_C_mul_X_pow, hdeg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    spectrumPolynomial_coeff_four, hlead, map_one, one_mul, pow_one, map_neg,
    spectrumCoeff]
  norm_num
  ring

private theorem spectrumPolynomial_shift_comp (lam : Spec5) (u : ℝ) :
    (spectrumPolynomial (shiftSpectrum lam u)).comp (X - C u) = spectrumPolynomial lam := by
  simp only [spectrumPolynomial, prod_comp, shiftSpectrum, sub_comp, X_comp, C_comp, map_sub]
  apply Finset.prod_congr rfl
  intro i _
  ring

/-- The shifted polynomial test feeds the existing cycle reconstruction. -/
theorem BranchCCondition.realizable {lam : Spec5} (hC : BranchCCondition lam) :
    RealizableSpec5 lam := by
  obtain ⟨u, j, hu, hul, input⟩ := hC
  let mu := shiftSpectrum lam u
  let t := trace5 lam - 5 * u
  have ht : 0 < t := by dsimp [t]; linarith
  obtain ⟨z, p, N, B, Y, c0, h⟩ := BranchC.PolynomialTest.reconstruction ht input
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hsymm, _, hnonneg, hchar⟩ :=
    branchC_sufficiency t u (spectrumCoeff mu 2) (spectrumCoeff mu 3)
      (spectrumCoeff mu 4) (spectrumCoeff mu 5) j z p N B Y c0 h
  refine ⟨BranchC.shiftedRealization t u j z N B c0, ⟨?_, hnonneg hu⟩, ?_⟩
  · exact hsymm.add (Matrix.isSymm_one.smul u)
  · have hshift : trace5 mu = t := trace5_shiftSpectrum lam u
    rw [HasSpectrum5, BranchC.shiftedRealization_charpoly,
      show (BranchC.realization t j z N B c0).charpoly = spectrumPolynomial mu by
        rw [spectrumPolynomial_expanded, hshift]; exact hchar]
    exact spectrumPolynomial_shift_comp lam u

end Sniep5
