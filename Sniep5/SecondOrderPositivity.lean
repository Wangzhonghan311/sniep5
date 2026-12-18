module

public import Sniep5.Spectrum
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # Extremal shifts and isospectral positivity

Section 3 of the manuscript. The orthogonal orbit handles eigenvalue multiplicities
throughout the compactness, interior, and perturbation arguments.
-/

@[expose] public section

namespace Sniep5

open Matrix Polynomial Set Filter
open scoped Matrix Topology BigOperators

local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ

/-- Orthogonal diagonalization with the eigenvalues in the caller's indexing,
including arbitrary orders and repeated roots. -/
theorem HasSpectrum5.orthogonal_diagonalization {M : Mat} {lam : Spec5}
    (hs : HasSpectrum5 M lam) (hm : M.IsSymm) :
    ∃ Q : Mat, Qᵀ * Q = 1 ∧ M = Qᵀ * diagonal lam * Q := by
  classical
  let D := diagonal lam
  have hM : M.IsHermitian := isHermitian_iff_isSymm.mpr hm
  have hD : D.IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_diagonal _)
  have he := (hM.eigenvalues_eq_eigenvalues_iff hD).2
    (hs.trans (charpoly_diagonal lam).symm)
  let U := hD.eigenvectorUnitary * star hM.eigenvectorUnitary
  refine ⟨U, ?_, ?_⟩
  · simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  · have eq := hM.spectral_theorem
    rw [he, ← hD.conjStarAlgAut_star_eigenvectorUnitary,
      ← Unitary.conjStarAlgAut_mul_apply] at eq
    simpa [U, star_eq_conjTranspose, mul_assoc] using eq

theorem shiftSpectrum_charpoly {M : Mat} {lam : Spec5} (hs : HasSpectrum5 M lam) (u : ℝ) :
    HasSpectrum5 (M - u • 1) (shiftSpectrum lam u) := by
  rw [HasSpectrum5, smul_one_eq_diagonal]
  change (M - scalar _ u).charpoly = _
  rw [charpoly_sub_scalar, hs]
  simp only [spectrumPolynomial, prod_comp, sub_comp, X_comp, C_comp, shiftSpectrum, map_sub]
  exact Finset.prod_congr rfl fun _ _ => by ring

theorem HasSpectrum5.smul {M : Mat} {lam : Spec5} (hs : HasSpectrum5 M lam)
    (hm : M.IsSymm) (c : ℝ) : HasSpectrum5 (c • M) (c • lam) := by
  obtain ⟨Q, hQ, rfl⟩ := hs.orthogonal_diagonalization hm
  rw [HasSpectrum5, ← smul_mul_assoc, ← Matrix.mul_smul, ← diagonal_smul,
    charpoly_orthogonal_conj _ _ hQ, charpoly_diagonal]
  rfl

theorem IsSymmNonneg5.smul {M : Mat} (hm : IsSymmNonneg5 M) {c : ℝ} (hc : 0 ≤ c) :
    IsSymmNonneg5 (c • M) :=
  ⟨hm.1.smul _, fun i j => mul_nonneg hc (hm.2 i j)⟩

theorem RealizableSpec5.smul_pos {lam : Spec5} (h : RealizableSpec5 lam) {c : ℝ} (hc : 0 < c) :
    RealizableSpec5 (c • lam) := by
  obtain ⟨M, hm, hs⟩ := h
  exact ⟨_, hm.smul hc.le, hs.smul hm.1 c⟩

theorem RealizableSpec5.trace_nonneg {lam : Spec5} (h : RealizableSpec5 lam) : 0 ≤ trace5 lam := by
  obtain ⟨M, hm, hs⟩ := h
  rw [← hs.trace_eq]
  exact Finset.sum_nonneg fun i _ => hm.2 i i

theorem symm_conjugate {M : Mat} (hM : M.IsSymm) (Q : Mat) :
    (Qᵀ * M * Q).IsSymm := by
  simp [Matrix.IsSymm, hM.eq, mul_assoc]

theorem strictly_positive_not_extreme {M : Mat} {lam : Spec5} (hm : M.IsSymm)
    (hp : ∀ i j, 0 < M i j) (hs : HasSpectrum5 M lam) : ¬ IsExtremeSpectrum5 lam := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun k => M k k) Finset.univ_nonempty
  intro he
  apply he.2 (M i i) (hp i i)
  refine ⟨_, ⟨hm.sub (isSymm_one.smul _), fun j k => ?_⟩, shiftSpectrum_charpoly hs _⟩
  by_cases h : j = k
  · subst k
    simpa using sub_nonneg.mpr (hi j (Finset.mem_univ j))
  · simpa [Matrix.one_apply, h] using (hp j k).le

/-- A single orthogonal frame gives a continuous family even at a multiple eigenvalue. -/
theorem strictly_positive_interior {M : Mat} {lam : Spec5} (hm : M.IsSymm)
    (hp : ∀ i j, 0 < M i j) (hs : HasSpectrum5 M lam) :
    ∃ δ > 0, ∀ mu : Spec5, (∀ i, |mu i - lam i| < δ) → RealizableSpec5 mu := by
  obtain ⟨Q, hQ, eq⟩ := hs.orthogonal_diagonalization hm
  let F (mu : Spec5) := Qᵀ * diagonal mu * Q
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hpos : ∀ᶠ mu in 𝓝 lam, ∀ i j, 0 < F mu i j := by
    simp only [Filter.eventually_all]
    intro i j
    exact ((hF.matrix_elem i j).continuousAt.tendsto).eventually
      (lt_mem_nhds (by simpa only [F, ← eq] using hp i j))
  obtain ⟨δ, hd, hb⟩ := Metric.mem_nhds_iff.mp hpos
  refine ⟨δ, hd, fun mu hmu => ⟨F mu, ⟨symm_conjugate (isSymm_diagonal _) _, ?_⟩, ?_⟩⟩
  · have hdist : dist mu lam < δ := (dist_pi_lt_iff hd).2 (by simpa [Real.dist_eq] using hmu)
    exact fun i j => (hb hdist i j).le
  · exact (charpoly_orthogonal_conj _ _ hQ).trans (charpoly_diagonal _)

private theorem orthogonal_dot {Q : Mat} (hq : Qᵀ * Q = 1) (x : Spec5) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
  rw [← vecMul_transpose Q x, ← dotProduct_mulVec, vecMul_transpose,
    mulVec_mulVec, hq, one_mulVec]

private theorem rayleigh_diagonalization {M Q : Mat} {lam : Spec5}
    (eq : M = Qᵀ * diagonal lam * Q) (x : Spec5) :
    x ⬝ᵥ (M *ᵥ x) = ∑ j, lam j * (Q *ᵥ x) j ^ 2 := by
  rw [eq, mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem abs_rayleigh_le {M : Mat} (hm : ∀ i j, 0 ≤ M i j) (x : Spec5) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ (fun i => |x i|) ⬝ᵥ (M *ᵥ fun i => |x i|) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.abs_sum_le_sum_abs ..).trans
  simp [abs_mul, abs_of_nonneg (hm _ _)]

/-- The Rayleigh quotient of the entrywise absolute value bounds the modulus
of every eigenvalue, including for reducible realizations. -/
theorem RealizableSpec5.abs_le_perron {lam : Spec5} (hr : RealizableSpec5 lam)
    (ho : IsOrdered5 lam) (i : Fin 5) : |lam i| ≤ lam 0 := by
  obtain ⟨M, hm, hs⟩ := hr
  obtain ⟨Q, hQ, eq⟩ := hs.orthogonal_diagonalization hm.1
  have ht (j : Fin 5) : lam j ≤ lam 0 := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ho
    fin_cases j <;> dsimp <;> linarith
  let e : Spec5 := Pi.single i 1
  let x := Qᵀ *ᵥ e
  have hx : Q *ᵥ x = e := by simp [x, mulVec_mulVec, mul_eq_one_comm.mp hQ]
  let y : Spec5 := fun j => |x j|
  have hn : ∑ j, (Q *ᵥ y) j ^ 2 = 1 := by
    simp only [sq]
    change (Q *ᵥ y) ⬝ᵥ (Q *ᵥ y) = 1
    rw [orthogonal_dot hQ]
    have h := orthogonal_dot hQ x
    rw [hx] at h
    simpa [y, dotProduct, ← abs_mul, e, Pi.single_apply] using h.symm
  have heig := rayleigh_diagonalization eq x
  rw [hx] at heig
  simp [e, Pi.single_apply] at heig
  calc
    |lam i| = |x ⬝ᵥ (M *ᵥ x)| := by rw [heig]
    _ ≤ y ⬝ᵥ (M *ᵥ y) := abs_rayleigh_le hm.2 x
    _ = _ := rayleigh_diagonalization eq y
    _ ≤ ∑ j, lam 0 * (Q *ᵥ y) j ^ 2 :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ht j) (sq_nonneg _)
    _ = lam 0 := by rw [← Finset.mul_sum, hn, mul_one]

theorem RealizableSpec5.perron {lam : Spec5} (hr : RealizableSpec5 lam)
    (ho : IsOrdered5 lam) : PerronCondition lam :=
  ⟨(abs_nonneg _).trans (hr.abs_le_perron ho 0), (neg_le_abs _).trans (hr.abs_le_perron ho 4)⟩

/-! ## The maximal common shift -/

theorem compact_orthogonal : IsCompact {Q : Mat | Qᵀ * Q = 1} := by
  refine (isCompact_Icc (α := ℝ) (a := -1) (b := 1)).matrix.of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro Q hQ i j
  have hd := congrArg (fun A : Mat => A j j) hQ
  change ∑ k, Q k j * Q k j = (1 : Mat) j j at hd
  rw [one_apply_eq] at hd
  have hle := Finset.single_le_sum (f := fun k => Q k j * Q k j)
    (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact ⟨by nlinarith, by nlinarith⟩

theorem isClosed_nonnegative : IsClosed {M : Mat | ∀ i j, 0 ≤ M i j} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le continuous_const (continuous_id.matrix_elem i j)

/-- The entire realization fiber is a closed part of the compact orthogonal orbit. -/
theorem isCompact_realizationFiber (lam : Spec5) :
    IsCompact {M : Mat | IsSymmNonneg5 M ∧ HasSpectrum5 M lam} := by
  let F (Q : Mat) := Qᵀ * diagonal lam * Q
  have hc := compact_orthogonal.image (f := F) (by dsimp [F]; fun_prop)
  convert hc.inter_right isClosed_nonnegative using 1
  ext M
  constructor
  · rintro ⟨hm, hs⟩
    obtain ⟨Q, hQ, eq⟩ := hs.orthogonal_diagonalization hm.1
    exact ⟨⟨Q, hQ, eq.symm⟩, hm.2⟩
  · rintro ⟨⟨Q, hQ, rfl⟩, hn'⟩
    exact ⟨⟨symm_conjugate (isSymm_diagonal _) Q, hn'⟩,
      (charpoly_orthogonal_conj _ _ hQ).trans (charpoly_diagonal _)⟩

/-- Maximize over shifts and orthogonal frames simultaneously. -/
theorem maximal_shift {lam : Spec5} (hr : RealizableSpec5 lam)
    (_ho : IsOrdered5 lam) (hl : StrictLowTrace lam) :
    ∃ u ∈ Icc 0 (trace5 lam / 5), RealizableSpec5 (shiftSpectrum lam u) ∧
      ∀ v, u < v → ¬ RealizableSpec5 (shiftSpectrum lam v) := by
  let I := Icc 0 (trace5 lam / 5)
  let F (p : ℝ × Mat) := p.2ᵀ * diagonal (shiftSpectrum lam p.1) * p.2
  let S := (I ×ˢ {Q : Mat | Qᵀ * Q = 1}) ∩ {p | ∀ i j, 0 ≤ F p i j}
  have hf : Continuous F := by
    have hd : Continuous (fun p : ℝ × Mat => shiftSpectrum lam p.1) :=
      continuous_pi fun i => continuous_const.sub continuous_fst
    exact continuous_snd.matrix_transpose.matrix_mul hd.matrix_diagonal |>.matrix_mul continuous_snd
  have hc : IsCompact S := (isCompact_Icc.prod compact_orthogonal).inter_right
    (isClosed_nonnegative.preimage hf)
  have proj (u : ℝ) : (∃ Q, (u, Q) ∈ S) ↔ u ∈ I ∧ RealizableSpec5 (shiftSpectrum lam u) := by
    constructor
    · rintro ⟨Q, ⟨hu, hQ⟩, hp⟩
      exact ⟨hu, _, ⟨symm_conjugate (isSymm_diagonal _) Q, hp⟩,
        (charpoly_orthogonal_conj _ _ hQ).trans (charpoly_diagonal _)⟩
    · rintro ⟨hu, M, hm, hs⟩
      obtain ⟨Q, hQ, eq⟩ := hs.orthogonal_diagonalization hm.1
      refine ⟨Q, ⟨hu, hQ⟩, ?_⟩
      change ∀ i j, 0 ≤ (Qᵀ * Matrix.diagonal (shiftSpectrum lam u) * Q) i j
      rw [← eq]
      exact hm.2
  have hz : RealizableSpec5 (shiftSpectrum lam 0) := by
    rwa [show shiftSpectrum lam 0 = lam by ext; simp [shiftSpectrum]]
  obtain ⟨Q, hQ⟩ := (proj 0).2 ⟨⟨le_rfl, by linarith [hl.1]⟩, hz⟩
  obtain ⟨⟨u, U⟩, hu, hmax⟩ := hc.exists_isMaxOn ⟨_, hQ⟩ continuous_fst.continuousOn
  obtain ⟨hi, hreal⟩ := (proj u).1 ⟨U, hu⟩
  refine ⟨u, hi, hreal, fun v hv hv' => ?_⟩
  have ht := hv'.trace_nonneg
  rw [trace5_shiftSpectrum] at ht
  obtain ⟨V, hV⟩ := (proj v).2 ⟨⟨hi.1.trans hv.le, by linarith⟩, hv'⟩
  exact hv.not_ge (hmax hV)

/-- The positive-trace endpoint, its normalization, and rescaling of every
normalized realization. -/
theorem maximal_shift_normalization {lam : Spec5} (ho : IsOrdered5 lam) (hl : StrictLowTrace lam)
    {u : ℝ} (hu : 0 ≤ u) (hlt : u < trace5 lam / 5)
    (hr : RealizableSpec5 (shiftSpectrum lam u))
    (hmax : ∀ v, u < v → ¬ RealizableSpec5 (shiftSpectrum lam v)) :
    let mu := shiftSpectrum lam u
    let nu : Spec5 := fun i => mu i / mu 0
    0 < mu 0 ∧ IsExtremeSpectrum5 mu ∧ InU1 nu ∧ IsExtremeSpectrum5 nu ∧
      RealizableSpec5 nu ∧ ∀ A : Mat, IsSymmNonneg5 A → HasSpectrum5 A nu →
        IsSymmNonneg5 (mu 0 • A) ∧ HasSpectrum5 (mu 0 • A) mu := by
  let mu := shiftSpectrum lam u
  let nu : Spec5 := fun i => mu i / mu 0
  have ht : 0 < trace5 mu := by
    change 0 < trace5 (shiftSpectrum lam u)
    rw [trace5_shiftSpectrum]
    linarith
  have h3 : trace5 mu < mu 2 := by
    change trace5 (shiftSpectrum lam u) < lam 2 - u
    rw [trace5_shiftSpectrum]
    linarith [hl.2]
  obtain ⟨ha, hb, hc, hd⟩ := ho
  have hom : IsOrdered5 mu := ⟨sub_le_sub_right ha _, sub_le_sub_right hb _,
    sub_le_sub_right hc _, sub_le_sub_right hd _⟩
  have hp : 0 < mu 0 := ht.trans (h3.trans_le (hom.2.1.trans hom.1))
  have he : IsExtremeSpectrum5 mu := by
    refine ⟨hr, fun v hv h => hmax (u + v) (by linarith) ?_⟩
    convert h using 1
    ext i
    simp [mu, shiftSpectrum]; ring
  have hn : nu = (mu 0)⁻¹ • mu := by ext i; simp [nu, div_eq_inv_mul]
  have hs : mu 0 • nu = mu := by rw [hn, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have hrn : RealizableSpec5 nu := hn ▸ hr.smul_pos (inv_pos.mpr hp)
  have htn : trace5 nu = trace5 mu / mu 0 := by simp [trace5, nu, Finset.sum_div]
  have hu1 : InU1 nu := by
    refine ⟨div_self hp.ne', ⟨(div_le_div_iff_of_pos_right hp).2 hom.1,
      (div_le_div_iff_of_pos_right hp).2 hom.2.1, (div_le_div_iff_of_pos_right hp).2 hom.2.2.1,
      (div_le_div_iff_of_pos_right hp).2 hom.2.2.2⟩, (le_div_iff₀ hp).2 ?_, ?_⟩
    · linarith [(hr.perron hom).2]
    · exact ⟨htn ▸ div_pos ht hp, htn ▸ (div_lt_div_iff_of_pos_right hp).2 h3⟩
  refine ⟨hp, he, hu1, ⟨hrn, fun v hv h => he.2 (mu 0 * v) (mul_pos hp hv) ?_⟩,
    hrn, fun A hA hspec => ⟨hA.smul hp.le, by
      have h : HasSpectrum5 (mu 0 • A) (mu 0 • nu) := hspec.smul hA.1 _
      rwa [hs] at h⟩⟩
  convert h.smul_pos hp using 1
  ext i
  change mu i - mu 0 * v = mu 0 * (mu i / mu 0 - v)
  field_simp

/-! ## Zero support and the commutator image -/

/-- The symmetric matrices supported on the zeros of the given matrix. -/
def ZeroSupport (M : Mat) : Submodule ℝ Mat where
  carrier := {W | W.IsSymm ∧ ∀ i j, M i j ≠ 0 → W i j = 0}
  zero_mem' := ⟨isSymm_zero, by simp⟩
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, fun i j h => by simp [ha.2 i j h, hb.2 i j h]⟩
  smul_mem' := fun c _ ha => ⟨ha.1.smul c, fun i j h => by simp [ha.2 i j h]⟩

/-- Coordinate mask. On symmetric matrices this is the trace-orthogonal
projection onto the zero support of a symmetric matrix. -/
noncomputable def zeroProj (M : Mat) : Mat →ₗ[ℝ] Mat where
  toFun A := of fun i j => if M i j = 0 then A i j else 0
  map_add' A B := by ext i j; by_cases h : M i j = 0 <;> simp [h]
  map_smul' c A := by ext i j; by_cases h : M i j = 0 <;> simp [h]

@[simp] theorem zeroProj_apply (M A : Mat) (i j : Fin 5) :
    zeroProj M A i j = if M i j = 0 then A i j else 0 := rfl

def IsSkew5 (K : Mat) : Prop := Kᵀ = -K

private abbrev commut (M K : Mat) := M * K - K * M

private theorem symm_commut {M K : Mat} (hm : M.IsSymm) (hk : IsSkew5 K) :
    (commut M K).IsSymm := by
  change (_ - _)ᵀ = _
  simp [transpose_sub, transpose_mul, hm.eq, (show Kᵀ = -K from hk), commut]
  abel

theorem zeroProj_mem {M A : Mat} (hm : M.IsSymm) (ha : A.IsSymm) :
    zeroProj M A ∈ ZeroSupport M := by
  refine ⟨IsSymm.ext fun i j => ?_, fun i j h => by simp [h]⟩
  simp [hm.apply j i, ha.apply j i]

theorem zeroProj_fixed {M A : Mat} (ha : A ∈ ZeroSupport M) : zeroProj M A = A := by
  ext i j
  by_cases h : M i j = 0 <;> simp [h, ha.2]

private def tangentImage (M : Mat) : Submodule ℝ Mat where
  carrier := {W | ∃ K, IsSkew5 K ∧ zeroProj M (commut M K) = W}
  zero_mem' := ⟨0, by simp [IsSkew5], by simp⟩
  add_mem' := by
    rintro _ _ ⟨A, ha, rfl⟩ ⟨B, hb, rfl⟩
    refine ⟨A + B, by unfold IsSkew5 at *; simp [ha, hb, add_comm], ?_⟩
    rw [show commut M (A + B) = commut M A + commut M B by unfold commut; noncomm_ring, map_add]
  smul_mem' := by
    rintro c _ ⟨A, ha, rfl⟩
    exact ⟨c • A, by unfold IsSkew5 at *; simp [ha], by simp [commut, ← smul_sub]⟩

/-- Extending a functional by symmetric projection gives its trace representative
on the zero support. Using both ordered entries handles off-diagonal weights. -/
private noncomputable def symMask (M : Mat) : Mat →ₗ[ℝ] Mat :=
  (zeroProj M).comp ((1 / 2 : ℝ) • (LinearMap.id + (Matrix.transposeLinearEquiv _ _ ℝ ℝ).toLinearMap))

private theorem symMask_apply (M A : Mat) :
    symMask M A = zeroProj M ((1 / 2 : ℝ) • (A + Aᵀ)) := rfl

private theorem symMask_symm {M A : Mat} (ha : A.IsSymm) :
    symMask M A = zeroProj M A := by
  rw [symMask_apply, ha.eq, ← two_smul ℝ, smul_smul]
  norm_num

private noncomputable def traceRep (M : Mat) (f : Mat →ₗ[ℝ] ℝ) : Mat :=
  of fun i j => f (symMask M (single i j 1))

private theorem traceRep_mem {M : Mat} (hm : M.IsSymm) (f : Mat →ₗ[ℝ] ℝ) :
    traceRep M f ∈ ZeroSupport M := by
  constructor
  · apply IsSymm.ext
    intro i j
    simp [traceRep, symMask_apply, add_comm]
  · intro i j hij
    change f _ = 0
    rw [← map_zero f]
    congr 1
    ext a b
    by_cases hab : M a b = 0
    · have h₁ : ¬ (i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact hij hab
      have h₂ : ¬ (j = a ∧ i = b) := by rintro ⟨rfl, rfl⟩; exact hij ((hm.apply _ _).trans hab)
      simp [symMask_apply, hab, h₁, h₂]
    · simp [symMask_apply, hab]

private theorem traceRep_pair {M A : Mat} (f : Mat →ₗ[ℝ] ℝ) (ha : A.IsSymm) :
    (traceRep M f * A).trace = f (zeroProj M A) := by
  let g := f.comp (symMask M)
  have h := congrArg g (matrix_eq_sum_single A)
  have single_eq (i j : Fin 5) : (single i j (A i j) : Mat) = A i j • single i j 1 := by simp
  simp only [map_sum, single_eq, map_smul, smul_eq_mul] at h
  rw [← symMask_symm ha]
  change _ = g A
  rw [h]
  unfold Matrix.trace
  simp only [diag_apply, Matrix.mul_apply, traceRep, of_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [ha.apply j i]
    exact mul_comm _ _

theorem trace_mul_zeroProj {M : Mat} (hm : M.IsSymm) (Z A : Mat) (hz : Z ∈ ZeroSupport M) :
    (Z * zeroProj M A).trace = (Z * A).trace := by
  unfold Matrix.trace
  simp only [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : M j i = 0
  · simp [h]
  · simp [h, hz.2 i j (fun hh => h ((hm.apply i j).trans hh))]

/-- Trace-pairing form of the finite-dimensional range/annihilator identity. -/
theorem mem_commutator_image_iff {M W : Mat} (hm : M.IsSymm) (hw : W ∈ ZeroSupport M) :
    (∃ K, IsSkew5 K ∧ zeroProj M (M * K - K * M) = W) ↔
      ∀ Z ∈ ZeroSupport M, (∀ K, IsSkew5 K → (Z * (M * K - K * M)).trace = 0) →
        (Z * W).trace = 0 := by
  constructor
  · rintro ⟨K, hk, rfl⟩ Z hz h
    rw [trace_mul_zeroProj hm _ _ hz, h K hk]
  · intro hall
    change W ∈ tangentImage M
    by_contra h
    obtain ⟨f, hW, hf⟩ := Submodule.exists_le_ker_of_notMem h
    have hpair := hall _ (traceRep_mem hm f) fun K hk =>
      (traceRep_pair f (symm_commut hm hk)).trans (hf ⟨K, hk, rfl⟩)
    rw [traceRep_pair f hw.1, zeroProj_fixed hw] at hpair
    exact hW hpair

/-! ## Exponential conjugation -/

section Exponential

open NormedSpace Asymptotics
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Quadratic Taylor coefficient along a varying generator. -/
private theorem exp_quadratic {A : ℝ → Mat} {a : Mat} (ha : Tendsto A (𝓝[>] 0) (𝓝 a)) :
    ∃ B : ℝ → Mat, Tendsto B (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • a ^ 2)) ∧
      ∀ t > 0, exp (t • A t) = 1 + t • A t + t ^ 2 • B t := by
  let R (x : Mat) := exp x - (1 + x + (1 / 2 : ℝ) • x ^ 2)
  have ho : R =O[𝓝 0] fun x => ‖x‖ ^ 3 := by
    have h := (exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := Mat)).isBigO_sub_partialSum_pow 3
    simpa [R, FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      expSeries_apply_eq, Nat.factorial] using h
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hx : Tendsto (fun t => t • A t) (𝓝[>] 0) (𝓝 0) := by simpa using ht.smul ha
  obtain ⟨C, hC⟩ := (ho.comp_tendsto hx).bound
  let r (t : ℝ) := (t ^ 2)⁻¹ • R (t • A t)
  have hr : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t => C * t * ‖A t‖ ^ 3)
    · filter_upwards [hC, self_mem_nhdsWithin] with t hb (htp : 0 < t)
      change ‖R (t • A t)‖ ≤ C * ‖‖t • A t‖ ^ 3‖ at hb
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos htp,
        abs_of_nonneg (mul_nonneg (pow_nonneg htp.le 3) (pow_nonneg (norm_nonneg _) 3)), mul_pow] at hb
      simp only [r, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos htp 2))]
      rw [← div_eq_inv_mul, div_le_iff₀ (pow_pos htp 2)]
      linarith only [hb]
    · simpa using (tendsto_const_nhds (x := C)).mul ht |>.mul (ha.norm.pow 3)
  refine ⟨fun t => (1 / 2 : ℝ) • A t ^ 2 + r t, by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).smul (ha.pow 2) |>.add hr, ?_⟩
  intro t ht
  simp only [r, smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 ht.ne'), one_smul, R]
  rw [smul_pow, smul_smul, mul_comm (1 / 2 : ℝ)]
  abel

private theorem exp_skew_orthogonal {X : Mat} (hx : Xᵀ = -X) :
    (exp X)ᵀ * exp X = 1 := by
  rw [← Matrix.exp_transpose, hx, ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left,
    neg_add_cancel, exp_zero]

private theorem expanded_conjugation (M K D : Mat) (t : ℝ) :
    (1 + t • K + t ^ 2 • D)ᵀ * M * (1 + t • K + t ^ 2 • D) =
    M + t • (Kᵀ * M + M * K) +
      t ^ 2 • (Dᵀ * M + M * D + (K + t • D)ᵀ * M * (K + t • D)) := by
  simp only [transpose_add, transpose_smul, transpose_one, add_mul, mul_add,
    one_mul, mul_one, smul_mul_assoc, Matrix.mul_smul, smul_add, smul_smul]
  module

/-- Along the curve generated by `t • K + t ^ 2 • L`, the normalized second-order
remainder tends to the following explicit double commutator correction. -/
private theorem conjugation_jet (M K L : Mat) (hk : Kᵀ = -K) (hl : Lᵀ = -L) :
    ∃ (Q R : ℝ → Mat), Tendsto Q (𝓝[>] 0) (𝓝 1) ∧ (∀ t, (Q t)ᵀ * Q t = 1) ∧
      Tendsto R (𝓝[>] 0) (𝓝 (M * L - L * M + (1 / 2 : ℝ) •
        ((M * K - K * M) * K - K * (M * K - K * M)))) ∧
      ∀ t > 0, (Q t)ᵀ * M * Q t = M + t • (M * K - K * M) + t ^ 2 • R t := by
  let A (t : ℝ) := K + t • L
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hA : Tendsto A (𝓝[>] 0) (𝓝 K) := by
    simpa [A] using (tendsto_const_nhds (x := K)).add (ht.smul (tendsto_const_nhds (x := L)))
  obtain ⟨B, hB, hq⟩ := exp_quadratic hA
  let D (t : ℝ) := L + B t
  let d := L + (1 / 2 : ℝ) • K ^ 2
  have hD : Tendsto D (𝓝[>] 0) (𝓝 d) := tendsto_const_nhds.add hB
  let G (t : ℝ) := K + t • D t
  have hG : Tendsto G (𝓝[>] 0) (𝓝 K) := by
    simpa [G] using (tendsto_const_nhds (x := K)).add (ht.smul hD)
  refine ⟨fun t => exp (t • A t), fun t => (D t)ᵀ * M + M * D t + (G t)ᵀ * M * G t, ?_, ?_, ?_, ?_⟩
  · have hx : Tendsto (fun t => t • A t) (𝓝[>] 0) (𝓝 0) := by simpa using ht.smul hA
    simpa [Function.comp_def] using (exp_continuous.continuousAt.tendsto.comp hx)
  · intro t
    apply exp_skew_orthogonal
    simp [A, hk, hl, smul_add, add_comm]
  · have eq : dᵀ * M + M * d + Kᵀ * M * K =
        M * L - L * M + (1 / 2 : ℝ) • ((M * K - K * M) * K - K * (M * K - K * M)) := by
      simp only [d, transpose_add, transpose_smul, Matrix.transpose_pow, hk, hl, neg_sq]
      simp only [sq, add_mul, mul_add, sub_mul, mul_sub, neg_mul, smul_mul_assoc, Matrix.mul_smul,
        smul_sub, mul_assoc]
      module
    rw [← eq]
    have tr (X : Mat) : ContinuousAt (fun Z : Mat => Zᵀ) X := by fun_prop
    exact (((tr d).tendsto.comp hD).mul tendsto_const_nhds).add
      (tendsto_const_nhds.mul hD) |>.add ((((tr K).tendsto.comp hG).mul tendsto_const_nhds).mul hG)
  · intro t ht'
    have eq : exp (t • A t) = 1 + t • K + t ^ 2 • D t := by
      rw [hq t ht']
      simp only [A, D, smul_add, smul_smul, sq, add_assoc]
    dsimp only
    rw [eq, expanded_conjugation]
    simp [G, hk, sub_eq_add_neg, add_comm]

/-- Positivity of the first nonvanishing coefficient at every zero entry.
Finiteness gives a common positive time for all entries. -/
private theorem positive_of_jet {M K L : Mat} (hm : ∀ i j, 0 ≤ M i j)
    (hk : Kᵀ = -K) (hl : Lᵀ = -L)
    (h : ∀ i j, M i j = 0 → 0 < (M * K - K * M) i j ∨
      ((M * K - K * M) i j = 0 ∧ 0 < (M * L - L * M + (1 / 2 : ℝ) •
        ((M * K - K * M) * K - K * (M * K - K * M))) i j)) :
    ∃ Q : Mat, Qᵀ * Q = 1 ∧ ∀ i j, 0 < (Qᵀ * M * Q) i j := by
  obtain ⟨Q, R, _, hQ, hR, heq⟩ := conjugation_jet M K L hk hl
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  suffices ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, 0 < ((Q t)ᵀ * M * Q t) i j by
    obtain ⟨t, h⟩ := this.exists
    exact ⟨_, hQ t, h⟩
  simp only [Filter.eventually_all]
  intro i j
  let b := (M * K - K * M) i j
  let c := (M * L - L * M + (1 / 2 : ℝ) • ((M * K - K * M) * K - K * (M * K - K * M))) i j
  have hc : Tendsto (fun t => R t i j) (𝓝[>] 0) (𝓝 c) :=
    ((continuous_id.matrix_elem i j).continuousAt.tendsto.comp hR)
  have eq (t : ℝ) (ht : 0 < t) : ((Q t)ᵀ * M * Q t) i j = M i j + t * b + t ^ 2 * R t i j := by
    rw [heq t ht]; rfl
  rcases (hm i j).eq_or_lt with hz | hp
  · rcases h i j hz.symm with hb | ⟨hb, hc'⟩
    · have ht' : Tendsto (fun t => b + t * R t i j) (𝓝[>] 0) (𝓝 b) := by
        simpa using (tendsto_const_nhds (x := b)).add (ht.mul hc)
      filter_upwards [self_mem_nhdsWithin, ht'.eventually (lt_mem_nhds hb)] with t ht hp'
      rw [eq t ht, ← hz]
      nlinarith only [mul_pos ht hp']
    · filter_upwards [self_mem_nhdsWithin, hc.eventually (lt_mem_nhds hc')] with t ht hp'
      rw [eq t ht, ← hz, show b = 0 from hb]
      simpa using mul_pos (pow_pos ht 2) hp'
  · have ht' : Tendsto (fun t => M i j + t * b + t ^ 2 * R t i j) (𝓝[>] 0) (𝓝 (M i j)) := by
      simpa using ((tendsto_const_nhds (x := M i j)).add (ht.mul (tendsto_const_nhds (x := b)))).add
        ((ht.pow 2).mul hc)
    filter_upwards [self_mem_nhdsWithin, ht'.eventually (lt_mem_nhds hp)] with t ht hpos
    rwa [eq t ht]

end Exponential

/-! ## Complementary certificates and second-order positivity -/

/-- A positive point on the orthogonal orbit. -/
def HasPositiveConjugate (M : Mat) : Prop :=
  ∃ Q : Mat, Qᵀ * Q = 1 ∧ ∀ i j, 0 < (Qᵀ * M * Q) i j

private theorem trace_commutator (A B C : Mat) :
    (A * (B * C - C * B)).trace = ((A * B - B * A) * C).trace := by
  rw [mul_sub, sub_mul, trace_sub, trace_sub, ← mul_assoc, trace_mul_cycle' A C B]
  simp [mul_assoc]

theorem commuting_of_annihilates {M Y : Mat} (hm : M.IsSymm) (hy : Y.IsSymm)
    (h : ∀ K, IsSkew5 K → (Y * (M * K - K * M)).trace = 0) : M * Y = Y * M := by
  let D := Y * M - M * Y
  have hd : Dᵀ = -D := by simp [D, transpose_sub, hm.eq, hy.eq]
  have hk : IsSkew5 Dᵀ := by change Dᵀᵀ = -Dᵀ; rw [transpose_transpose, hd, neg_neg]
  have hz := h Dᵀ hk
  rw [trace_commutator] at hz
  have hD : D = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp (by simpa only
    [conjTranspose_eq_transpose_of_trivial, D] using hz)
  exact (sub_eq_zero.mp hD).symm

/-- When the adjoint kernel is spanned by a commuting certificate, testing a
single trace pairing characterizes membership in the projected commutator image. -/
theorem mem_commutator_image_iff_trace_eq_zero {M Y W : Mat} (hm : M.IsSymm)
    (hY : Y ∈ ZeroSupport M) (hcomm : M * Y = Y * M)
    (hker : ∀ Z : Mat, Z.IsSymm → (∀ i j, M i j ≠ 0 → Z i j = 0) →
      (∀ K : Mat, IsSkew5 K → (Z * (M * K - K * M)).trace = 0) → ∃ c : ℝ, Z = c • Y)
    (hw : W ∈ ZeroSupport M) :
    (∃ L, IsSkew5 L ∧ zeroProj M (M * L - L * M) = W) ↔ (Y * W).trace = 0 := by
  rw [mem_commutator_image_iff hm hw]
  constructor
  · intro h
    apply h Y hY
    intro K _
    rw [trace_commutator, hcomm, sub_self, zero_mul, trace_zero]
  · intro h Z hZ hz
    obtain ⟨a, rfl⟩ := hker Z hZ.1 hZ.2 hz
    rw [smul_mul_assoc, trace_smul, h, smul_zero]

private def allOnes : Mat := of fun _ _ => 1

/-- Separating the tangent image from the open orthant gives a nonnegative
trace certificate. Only entries where the original matrix vanishes are tested. -/
theorem complementary_certificate {M : Mat} (hm : IsSymmNonneg5 M)
    (hn : ¬ HasPositiveConjugate M) :
    ∃ Y : Mat, Y ≠ 0 ∧ IsSymmNonneg5 Y ∧ M * Y = Y * M ∧ ∀ i j, M i j * Y i j = 0 := by
  classical
  let O : Set Mat := {A | ∀ i j, M i j = 0 → 0 < A i j}
  have hconv : Convex ℝ O := by
    intro A ha B hb a b ha' hb' hab i j hij
    change 0 < a * A i j + b * B i j
    rcases ha'.eq_or_lt with rfl | h
    · simpa [show b = 1 by linarith] using hb i j hij
    · exact add_pos_of_pos_of_nonneg (mul_pos h (ha i j hij)) (mul_nonneg hb' (hb i j hij).le)
  have hopen : IsOpen O := by
    simp only [O, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.matrix_elem i j)
  have hdis : Disjoint O (tangentImage M : Set Mat) := by
    apply Set.disjoint_left.mpr
    rintro W hW ⟨K, hk, rfl⟩
    apply hn
    apply positive_of_jet (L := 0) hm.2 hk (by simp)
    intro i j hij
    exact Or.inl (by simpa [hij] using hW i j hij)
  obtain ⟨g, u, hlo, hhi⟩ := geometric_hahn_banach_open hconv hopen (tangentImage M).convex hdis
  let f : Mat →ₗ[ℝ] ℝ := -g.toLinearMap
  have hfO {A} (ha : A ∈ O) : 0 < f A := by
    have hu := hhi 0 (tangentImage M).zero_mem
    simp only [map_zero] at hu
    exact neg_pos.mpr ((hlo A ha).trans_le hu)
  have hfT {A} (ha : A ∈ tangentImage M) : f A = 0 := by
    suffices g A = 0 by simpa [f] using this
    by_contra hne
    have h := hhi _ ((tangentImage M).smul_mem ((u - 1) / g A) ha)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h
    linarith
  let Y := traceRep M f
  have hY := traceRep_mem hm.1 f
  have hJ : zeroProj M allOnes ∈ O := fun i j hij => by simp [hij, allOnes]
  have hne : Y ≠ 0 := by
    intro hz
    have h := traceRep_pair (M := M) f (show allOnes.IsSymm from rfl)
    change (Y * allOnes).trace = _ at h
    rw [hz, zero_mul, trace_zero] at h
    exact (hfO hJ).ne h
  have hnonneg (i j : Fin 5) : 0 ≤ Y i j := by
    let E := symMask M (single i j 1)
    have hE (a b : Fin 5) : 0 ≤ E a b := by
      simp only [E, symMask_apply, zeroProj_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
        transpose_single, Matrix.single_apply]
      split_ifs <;> norm_num
    change 0 ≤ f E
    by_contra! h
    let t := (f allOnes + 1) / (-f E)
    have hj : allOnes ∈ O := fun _ _ _ => zero_lt_one
    have ht : 0 ≤ t := div_nonneg (by linarith [hfO hj]) (neg_pos.mpr h).le
    have hp := hfO (A := allOnes + t • E) (fun a b _ => by
      change 0 < 1 + t * E a b; linarith [mul_nonneg ht (hE a b)])
    rw [map_add, map_smul, smul_eq_mul] at hp
    have he : t * (-f E) = f allOnes + 1 := div_mul_cancel₀ _ (neg_ne_zero.mpr h.ne)
    linarith
  refine ⟨Y, hne, ⟨hY.1, hnonneg⟩, commuting_of_annihilates hm.1 hY.1 (fun K hk => ?_), ?_⟩
  · exact (traceRep_pair f (symm_commut hm.1 hk)).trans (hfT ⟨K, hk, rfl⟩)
  · intro i j
    exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (hY.2 i j))

private theorem positive_trace_ones {Y : Mat} (hy : IsSymmNonneg5 Y) (hne : Y ≠ 0) :
    0 < (Y * allOnes).trace := by
  have h : ∃ i j, Y i j ≠ 0 := by
    by_contra! hall
    exact hne (Matrix.ext fun i j => hall i j)
  obtain ⟨i, j, hij⟩ := h
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, allOnes, of_apply, mul_one]
  exact Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => hy.2 a b)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun b _ => hy.2 i b)
      ⟨j, Finset.mem_univ _, (hy.2 i j).lt_of_ne' hij⟩⟩

private theorem trace_double_commutator (Y A K : Mat) :
    (Y * (A * K - K * A)).trace = -(A * (Y * K - K * Y)).trace := by
  simp only [mul_sub, trace_sub]
  rw [trace_mul_cycle' Y K A, trace_mul_cycle' A K Y]
  abel

/-- Lemma 3.2 with the kernel of the adjoint specified by its trace
annihilator, exactly as tested by downstream support calculations. -/
theorem second_order_positivity {M Y : Mat} (hm : IsSymmNonneg5 M)
    (hne : Y ≠ 0) (hy : IsSymmNonneg5 Y) (hcomm : M * Y = Y * M)
    (hcomp : ∀ i j, M i j * Y i j = 0)
    (hker : ∀ W : Mat, W.IsSymm → (∀ i j, M i j ≠ 0 → W i j = 0) →
      (∀ L : Mat, IsSkew5 L → (W * (M * L - L * M)).trace = 0) → ∃ c : ℝ, W = c • Y)
    (hdir : ∃ K : Mat, IsSkew5 K ∧ zeroProj M (M * K - K * M) = 0 ∧
      ((M * K - K * M) * (Y * K - K * Y)).trace < 0) : HasPositiveConjugate M := by
  obtain ⟨K, hk, hzero, hneg⟩ := hdir
  let A := commut M K
  let N := (1 / 2 : ℝ) • commut A K
  have hsN : N.IsSymm := (symm_commut (symm_commut hm.1 hk) hk).smul _
  have hpair : 0 < (Y * N).trace := by
    rw [show Y * N = (1 / 2 : ℝ) • (Y * (A * K - K * A)) from Matrix.mul_smul ..,
      trace_smul, smul_eq_mul, trace_double_commutator]
    exact mul_pos (by norm_num) (neg_pos.mpr hneg)
  let c := (Y * N).trace / (Y * allOnes).trace
  have hmass := positive_trace_ones hy hne
  have hc : 0 < c := div_pos hpair hmass
  let W := zeroProj M (c • allOnes - N)
  have hw : W ∈ ZeroSupport M := zeroProj_mem hm.1
    (((show allOnes.IsSymm from rfl).smul c).sub hsN)
  have hY : Y ∈ ZeroSupport M := ⟨hy.1, fun i j h => (mul_eq_zero.mp (hcomp i j)).resolve_left h⟩
  have horth : (Y * W).trace = 0 := by
    change (Y * zeroProj M (c • allOnes - N)).trace = 0
    rw [trace_mul_zeroProj hm.1 _ _ hY, mul_sub, Matrix.mul_smul,
      trace_sub, trace_smul, smul_eq_mul, div_mul_cancel₀ _ hmass.ne', sub_self]
  obtain ⟨L, hl, hL⟩ := (mem_commutator_image_iff_trace_eq_zero hm.1 hY hcomm hker hw).2 horth
  apply positive_of_jet hm.2 hk hl
  intro i j hij
  have d := congrArg (fun B : Mat => B i j) hzero
  have l := congrArg (fun B : Mat => B i j) hL
  change zeroProj M (M * L - L * M) i j = zeroProj M (c • allOnes - N) i j at l
  simp only [zeroProj_apply, hij, ite_true, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    allOnes, of_apply, mul_one] at l
  refine Or.inr ⟨by simpa [hij] using d, ?_⟩
  change 0 < (M * L - L * M) i j + N i j
  rw [show (M * L - L * M) i j = c - N i j from l]
  linarith

theorem HasPositiveConjugate.exists_isospectral {M : Mat} (hp : HasPositiveConjugate M)
    (hm : M.IsSymm) :
    ∃ P : Mat, P.IsSymm ∧ (∀ i j, 0 < P i j) ∧ P.charpoly = M.charpoly := by
  obtain ⟨Q, hQ, h⟩ := hp
  exact ⟨_, symm_conjugate hm Q, h, charpoly_orthogonal_conj Q M hQ⟩

theorem HasPositiveConjugate.not_extreme {M : Mat} {lam : Spec5} (hp : HasPositiveConjugate M)
    (hm : M.IsSymm) (hs : HasSpectrum5 M lam) : ¬ IsExtremeSpectrum5 lam := by
  obtain ⟨P, hP, hpos, hpoly⟩ := hp.exists_isospectral hm
  exact strictly_positive_not_extreme hP hpos (hpoly.trans hs)

/-- Affine alternative on the zero entries, with no uniqueness of the certificate. -/
theorem affine_tangent {M N : Mat} (hm : IsSymmNonneg5 M) (hn : N.IsSymm)
    (hp : ∀ Y : Mat, Y ≠ 0 → IsSymmNonneg5 Y → M*Y=Y*M →
      (∀ i j, M i j*Y i j=0) → 0 < (Y*N).trace) :
    ∃ K : Mat, IsSkew5 K ∧ ∀ i j, M i j=0 → 0 < (M*K-K*M+N) i j := by
  classical
  by_contra hfail
  let O : Set Mat := {A | ∀ i j, M i j = 0 → 0 < A i j}
  have hconv : Convex ℝ O := by
    intro A ha B hb a b ha' hb' hab i j hij
    change 0 < a * A i j + b * B i j
    rcases ha'.eq_or_lt with rfl | h
    · simpa [show b = 1 by linarith] using hb i j hij
    · exact add_pos_of_pos_of_nonneg (mul_pos h (ha i j hij)) (mul_nonneg hb' (hb i j hij).le)
  have hopen : IsOpen O := by
    simp only [O, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.matrix_elem i j)
  let V : Set Mat := {A | ∃ t : ℝ, 0 ≤ t ∧ A + t • zeroProj M N ∈ O}
  have hc : Convex ℝ V := by
    rintro A ⟨t,ht,ha⟩ B ⟨s,hs,hb⟩ a b h1 h2 h3
    refine ⟨a*t+b*s, by positivity, ?_⟩
    rw [show a • A+b • B+(a*t+b*s) • zeroProj M N =
      a • (A+t • zeroProj M N)+b • (B+s • zeroProj M N) by
        rw [smul_add,smul_add,add_smul,smul_smul,smul_smul]; abel]
    exact hconv ha hb h1 h2 h3
  have ho : IsOpen V := by
    simp only [V,Set.ofPred_exists,Set.ofPred_and]
    apply isOpen_iUnion
    intro t
    by_cases ht : 0 ≤ t
    · simp [ht]
      exact hopen.preimage (f:=fun A : Mat => A+t • zeroProj M N) (by fun_prop)
    · simp [ht]
  have hdis : Disjoint V (tangentImage M : Set Mat) := by
    apply Set.disjoint_left.mpr
    rintro W ⟨t,ht,hW⟩ ⟨K,hk,rfl⟩
    let A := zeroProj M (commut M K)
    have hmem : ∃ s : ℝ, 0 < s ∧ A + s • zeroProj M N ∈ O := by
      rcases ht.eq_or_lt with h|h
      · subst t
        have hh : A ∈ O := by simpa only [zero_smul,add_zero] using hW
        have hcont : Continuous (fun s : ℝ => A+s • zeroProj M N) := by fun_prop
        have ev : ∀ᶠ s in 𝓝[>] (0:ℝ), A+s • zeroProj M N ∈ O :=
          (hcont.continuousWithinAt).eventually (hopen.mem_nhds (by simpa using hh))
        have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
        exact (hpos.and ev).exists
      · exact ⟨t,h,hW⟩
    obtain ⟨s,hs,hh⟩ := hmem
    apply hfail
    refine ⟨s⁻¹ • K, by unfold IsSkew5 at *; simp [hk], ?_⟩
    intro i j hij
    specialize hh i j hij
    simp only [A,commut,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,zeroProj_apply,hij,ite_true] at hh
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    simpa [mul_add,← mul_assoc,hs.ne'] using mul_pos (inv_pos.mpr hs) hh
  obtain ⟨g, u, hlo, hhi⟩ := geometric_hahn_banach_open hc ho (tangentImage M).convex hdis
  let f : Mat →ₗ[ℝ] ℝ := -g.toLinearMap
  have hfO {A} (ha : A ∈ V) : 0 < f A := by
    have hu := hhi 0 (tangentImage M).zero_mem
    simp only [map_zero] at hu
    exact neg_pos.mpr ((hlo A ha).trans_le hu)
  have hfP {A} (ha : A ∈ O) : 0 < f A := hfO ⟨0,le_rfl, by simpa using ha⟩
  have hfT {A} (ha : A ∈ tangentImage M) : f A = 0 := by
    suffices g A = 0 by simpa [f] using this
    by_contra hne
    have h := hhi _ ((tangentImage M).smul_mem ((u - 1) / g A) ha)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h
    linarith
  let Y := traceRep M f
  have hY := traceRep_mem hm.1 f
  have hJ : zeroProj M allOnes ∈ O := fun i j hij => by simp [hij, allOnes]
  have hne : Y ≠ 0 := by
    intro hz
    have h := traceRep_pair (M := M) f (show allOnes.IsSymm from rfl)
    change (Y * allOnes).trace = _ at h
    rw [hz, zero_mul, trace_zero] at h
    exact (hfP hJ).ne h
  have hnonneg (i j : Fin 5) : 0 ≤ Y i j := by
    let E := symMask M (single i j 1)
    have hE (a b : Fin 5) : 0 ≤ E a b := by
      simp only [E, symMask_apply, zeroProj_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
        transpose_single, Matrix.single_apply]
      split_ifs <;> norm_num
    change 0 ≤ f E
    by_contra! h
    let t := (f allOnes + 1) / (-f E)
    have hj : allOnes ∈ O := fun _ _ _ => zero_lt_one
    have ht : 0 ≤ t := div_nonneg (by linarith [hfP hj]) (neg_pos.mpr h).le
    have hp := hfP (A := allOnes + t • E) (fun a b _ => by
      change 0 < 1 + t * E a b; linarith [mul_nonneg ht (hE a b)])
    rw [map_add, map_smul, smul_eq_mul] at hp
    have he : t * (-f E) = f allOnes + 1 := div_mul_cancel₀ _ (neg_ne_zero.mpr h.ne)
    linarith
  apply (hp Y hne ⟨hY.1, hnonneg⟩ (commuting_of_annihilates hm.1 hY.1 (fun K hk => ?_)) ?_).not_ge
  · rw [show (Y*N).trace = f (zeroProj M N) from traceRep_pair f hn]
    by_contra! hh
    let t := (f allOnes + 1) / f (zeroProj M N)
    have hj : allOnes ∈ O := fun _ _ _ => zero_lt_one
    have ht : 0 ≤ t := div_nonneg (by linarith [hfP hj]) hh.le
    have h := hfO (A:=allOnes - t • zeroProj M N) ⟨t,ht,by simpa using hj⟩
    rw [map_sub,map_smul,smul_eq_mul,show t*f (zeroProj M N)=f allOnes+1 from div_mul_cancel₀ _ hh.ne'] at h
    linarith
  · intro i j
    exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (hY.2 i j))
  · exact (traceRep_pair f (symm_commut hm.1 hk)).trans (hfT ⟨K, hk, rfl⟩)

theorem simultaneous_second {M K : Mat} (hm : IsSymmNonneg5 M) (hk : IsSkew5 K)
    (hz : zeroProj M (M*K-K*M) = 0)
    (hp : ∀ Y : Mat, Y ≠ 0 → IsSymmNonneg5 Y → M*Y=Y*M →
      (∀ i j, M i j*Y i j=0) → ((M*K-K*M)*(Y*K-K*Y)).trace < 0) :
    HasPositiveConjugate M := by
  let A := commut M K
  let N := (1/2:ℝ) • commut A K
  have hn : N.IsSymm := (symm_commut (symm_commut hm.1 hk) hk).smul _
  have hpair : ∀ Y : Mat, Y ≠ 0 → IsSymmNonneg5 Y → M*Y=Y*M →
      (∀ i j, M i j*Y i j=0) → 0 < (Y*N).trace := by
    intro Y h1 h2 h3 h4
    rw [show Y * N = (1 / 2 : ℝ) • (Y * (A * K - K * A)) from Matrix.mul_smul ..,
      trace_smul, smul_eq_mul, trace_double_commutator]
    exact mul_pos (by norm_num) (neg_pos.mpr (hp Y h1 h2 h3 h4))
  obtain ⟨L,hl,hL⟩ := affine_tangent hm hn hpair
  apply positive_of_jet hm.2 hk hl
  intro i j hij
  have eq := congrArg (fun W : Mat => W i j) hz
  exact Or.inr ⟨by simpa [hij] using eq,hL i j hij⟩

section Rise
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem affine_rise {M N : Mat} (hm : IsSymmNonneg5 M) (hn : N.IsSymm)
    (hp : ∀ Y : Mat, Y ≠ 0 → IsSymmNonneg5 Y → M*Y=Y*M →
      (∀ i j, M i j*Y i j=0) → 0 < (Y*N).trace) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), HasPositiveConjugate (M+t • N) := by
  obtain ⟨K,hk,hpos⟩ := affine_tangent hm hn hp
  obtain ⟨Q,R,hq,hQ,hR,heq⟩ := conjugation_jet M K 0 hk (by simp)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  let B := M*K-K*M
  let G (t : ℝ) := B + (Q t)ᵀ*N*Q t + t • R t
  have hG : Tendsto G (𝓝[>] 0) (𝓝 (B+N)) := by
    have tr : Continuous (fun A : Mat => Aᵀ*N*A) := by fun_prop
    have hn' : Tendsto (fun t => (Q t)ᵀ*N*Q t) (𝓝[>] 0) (𝓝 N) := by
      simpa [Function.comp_def] using (tr.continuousAt.tendsto.comp hq)
    simpa [G] using ((tendsto_const_nhds (x:=B)).add hn').add (ht.smul hR)
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, 0 < (M+t • G t) i j := by
    simp only [Filter.eventually_all]
    intro i j
    have hg : Tendsto (fun t => G t i j) (𝓝[>] 0) (𝓝 ((B+N) i j)) :=
      (continuous_id.matrix_elem i j).continuousAt.tendsto.comp hG
    rcases (hm.2 i j).eq_or_lt with hz|h
    · filter_upwards [self_mem_nhdsWithin,hg.eventually (lt_mem_nhds (hpos i j hz.symm))]
        with t ht' h'
      simpa [← hz] using mul_pos ht' h'
    · have lim : Tendsto (fun t => M i j + t * G t i j) (𝓝[>] 0) (𝓝 (M i j)) := by
        simpa using (tendsto_const_nhds (x:=M i j)).add (ht.mul hg)
      exact lim.eventually (lt_mem_nhds h)
  filter_upwards [self_mem_nhdsWithin,ev] with t ht' h
  refine ⟨Q t,hQ t,?_⟩
  rw [show (Q t)ᵀ*(M+t • N)*Q t=M+t • G t by
    rw [mul_add,add_mul,heq t ht',Matrix.mul_smul,smul_mul_assoc]
    simp only [G,B,smul_add,smul_smul,sq]
    abel]
  exact h
end Rise
end Sniep5
