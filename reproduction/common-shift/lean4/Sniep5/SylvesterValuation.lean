module

public import Sniep5.ProjectionMod7
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace Sniep5

open scoped BigOperators
open Matrix Polynomial

theorem projection_degree_arithmetic : (251 : ℕ) = 12*20 + 21*11 - 11*20 := by decide

theorem quotient_degree_arithmetic : (144 : ℕ) = 251 - 20 - 3*29 := by decide

theorem subresultant_degree_arithmetic (i : ℕ) :
    10*21 + 19*12 + (∑ s ∈ Finset.range 10, s) + (∑ s ∈ Finset.range 19, s) -
      (∑ c ∈ Finset.Icc 2 29, c) - i = 220 - i := by
  have h : (∑ c ∈ Finset.Icc 2 29, c) = 434 := by decide
  rw [h, Finset.sum_range_id, Finset.sum_range_id]

/-- The second elementary symmetric coefficient of an ordered five-element list. -/
def spectralE2 (a b c d e : ℝ) : ℝ :=
  a*(b+c+d+e) + b*(c+d+e) + c*(d+e) + d*e

theorem delta_deriv_pos (l1 l2 l3 l4 l5 tau u : ℝ)
    (_h12 : l2 ≤ l1) (_h23 : l3 ≤ l2) (h3 : tau < l3) (_htau : 0 < tau)
    (hsum : tau = l1+l2+l3+l4+l5) (hu : 0 ≤ u) (ht : 5*u < tau) :
    let t := tau - 5*u
    let e2 := spectralE2 (l1-u) (l2-u) (l3-u) (l4-u) (l5-u)
    let sq := (l1-u)^2+(l2-u)^2+(l3-u)^2+(l4-u)^2+(l5-u)^2
    4*(t^2/3-e2) = 2*sq-2*t^2/3 ∧ 0 < 2*sq-2*t^2/3 := by
  dsimp [spectralE2]
  constructor
  · rw [hsum]
    ring
  · have hs : (tau-5*u)^2 < (l3-u)^2 := by
      have hmul : 0 < (l3-u-(tau-5*u))*(l3-u+(tau-5*u)) :=
        mul_pos (by linarith) (by linarith)
      nlinarith only [hmul]
    nlinarith only [hs, sq_nonneg (tau-5*u), sq_nonneg (l1-u), sq_nonneg (l2-u),
      sq_nonneg (l4-u), sq_nonneg (l5-u)]

/-- Delta evaluated at the shifted first three elementary symmetric coefficients. -/
noncomputable def shiftedDelta (tau e2 e3 u : ℝ) : ℝ :=
  Projection.delta (tau-5*u) (e2-4*tau*u+10*u^2) (e3-3*e2*u+6*tau*u^2-10*u^3)

theorem shiftedDelta_hasDerivAt (tau e2 e3 u : ℝ) :
    HasDerivAt (shiftedDelta tau e2 e3)
      (4*((tau-5*u)^2/3-(e2-4*tau*u+10*u^2))) u := by
  have hd := (((hasDerivAt_const u (Projection.delta tau e2 e3)).add
    ((hasDerivAt_id u).const_mul (4*(tau^2/3-e2)))).add
    (((hasDerivAt_id u).pow 2).const_mul (4*tau/3))).sub
    (((hasDerivAt_id u).pow 3).const_mul (20/9))
  convert hd using 1
  · funext v
    unfold shiftedDelta
    rw [Projection.delta_shift_expansion]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    ring
  · simp only [id_eq]
    ring

/-- Delta is strictly increasing through all nonnegative shifts of positive trace. -/
theorem delta_strictMonoOn (l1 l2 l3 l4 l5 tau e3 : ℝ)
    (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (h3 : tau < l3) (htau : 0 < tau)
    (hsum : tau = l1+l2+l3+l4+l5) :
    StrictMonoOn (shiftedDelta tau (spectralE2 l1 l2 l3 l4 l5) e3) (Set.Ico 0 (tau/5)) := by
  let e2 := spectralE2 l1 l2 l3 l4 l5
  refine strictMonoOn_of_deriv_pos (convex_Ico ..) (fun u _ =>
    (shiftedDelta_hasDerivAt tau e2 e3 u).continuousAt.continuousWithinAt) ?_
  intro u hu
  obtain ⟨hu0, hut⟩ := interior_subset hu
  rw [(shiftedDelta_hasDerivAt tau e2 e3 u).deriv]
  have hshift : e2-4*tau*u+10*u^2 = spectralE2 (l1-u) (l2-u) (l3-u) (l4-u) (l5-u) := by
    dsimp [e2, spectralE2]
    rw [hsum]
    ring
  rw [hshift]
  have ⟨heq, hpos⟩ := delta_deriv_pos l1 l2 l3 l4 l5 tau u h12 h23 h3 htau hsum hu0 (by linarith)
  rwa [heq]

theorem sylvester_exponent_identity (a b : ℕ) :
    let L := a+b
    L*(L+1)/2 - a*(a+1)/2 - b*(b+1)/2 = a*b := by
  dsimp only
  have twice (n : ℕ) : (n*(n+1)/2)*2 = n*(n+1) := by
    have hsum := Finset.sum_range_id_mul_two (n+1)
    rwa [Finset.sum_range_id, Nat.add_sub_cancel, mul_comm (n+1) n] at hsum
  have h : (a+b)*(a+b+1) = a*(a+1) + b*(b+1) + 2*(a*b) := by ring
  have ha := twice a
  have hb := twice b
  have hL := twice (a+b)
  omega

theorem sylvester_exponent_4_7 : (11*12/2 : ℕ) - 4*5/2 - 7*8/2 = 28 :=
  sylvester_exponent_identity 4 7

namespace Sylvester

variable {R : Type*} [CommRing R]

/-- The extra vanishing at the threshold is part of the coefficient weight. -/
def coeffWeight (a i : ℕ) : ℕ := if i = a then 1 else a-i

theorem coeffWeight_dvd (η : R) (P : R[X]) (a : ℕ)
    (h : ∀ i, η^(a-i) ∣ P.coeff i) (ha : η ∣ P.coeff a) :
    ∀ i, η^coeffWeight a i ∣ P.coeff i := by
  intro i
  by_cases hi : i = a
  · subst i
    simpa [coeffWeight] using ha
  · simpa [coeffWeight, hi] using h i

def colWeight (c : Fin 31) : ℕ := min (c : ℕ) 11

def rowWeightOriginal (i : Fin (11 + 20)) : ℕ :=
  i.addCases (fun j : Fin 11 => min (7 + (j : ℕ)) 11)
    (fun j : Fin 20 => min (4 + (j : ℕ)) 11)

/-- Put the four low-weight Q rows and the seven low-weight P rows first. -/
def orderIndex (i : Fin 31) : Fin 31 :=
  ⟨if 4 ≤ (i : ℕ) ∧ (i : ℕ) < 11 then (i : ℕ)+7
    else if 11 ≤ (i : ℕ) ∧ (i : ℕ) < 18 then (i : ℕ)-7 else (i : ℕ), by
    split_ifs <;> omega⟩

def rowOrder : Equiv.Perm (Fin 31) where
  toFun := orderIndex
  invFun := orderIndex
  left_inv := by decide
  right_inv := by decide

def rowWeight (i : Fin 31) : ℕ := rowWeightOriginal (rowOrder i)

def SylvesterMatrix (P Q : R[X]) : Matrix (Fin 31) (Fin 31) R :=
  (Polynomial.sylvester P Q 11 20)ᵀ.submatrix rowOrder id

noncomputable def scaledEntry (η : R) (P : R[X]) (a m s c : ℕ)
    (hp : ∀ i, η^coeffWeight a i ∣ P.coeff i) : R :=
  if c ∈ Set.Icc s (s+m) then
    η^(min c 11 + coeffWeight a (c-s) - min (a+s) 11) * (hp (c-s)).choose
  else 0

private theorem scaledEntry_mul (η : R) (P : R[X]) (a m s c : ℕ)
    (hp : ∀ i, η^coeffWeight a i ∣ P.coeff i) :
    η^min (a+s) 11 * scaledEntry η P a m s c hp =
      (if c ∈ Set.Icc s (s+m) then P.coeff (c-s) else 0) * η^min c 11 := by
  unfold scaledEntry
  split_ifs with hc
  · have hle : min (a+s) 11 ≤ min c 11 + coeffWeight a (c-s) := by
      rw [Set.mem_Icc] at hc
      unfold coeffWeight
      split_ifs <;> omega
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle, pow_add, mul_assoc,
      ← (hp (c-s)).choose_spec, mul_comm]
  · simp

private theorem dvd_scaledEntry (η : R) (P : R[X]) (a m s c : ℕ)
    (hp : ∀ i, η^coeffWeight a i ∣ P.coeff i) (hs : a+s < 11) (hc : 10 ≤ c) :
    η ∣ scaledEntry η P a m s c hp := by
  unfold scaledEntry
  split_ifs with hmem
  · have hpos : 0 < min c 11 + coeffWeight a (c-s) - min (a+s) 11 := by
      rw [Set.mem_Icc] at hmem
      unfold coeffWeight
      split_ifs <;> omega
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.ne_of_gt hpos)) _
  · exact dvd_zero _

noncomputable def scaledSylvester (η : R) (P Q : R[X])
    (hp : ∀ i, η^coeffWeight 4 i ∣ P.coeff i) (hq : ∀ i, η^coeffWeight 7 i ∣ Q.coeff i) :
    Matrix (Fin 31) (Fin 31) R :=
  fun i c => (rowOrder i).addCases
    (fun s : Fin 11 => scaledEntry η Q 7 20 s c hq)
    (fun s : Fin 20 => scaledEntry η P 4 11 s c hp)

theorem sylvester_scaling (η : R) (P Q : R[X])
    (hp : ∀ i, η^coeffWeight 4 i ∣ P.coeff i) (hq : ∀ i, η^coeffWeight 7 i ∣ Q.coeff i) :
    Matrix.diagonal (fun i => η^rowWeight i) * scaledSylvester η P Q hp hq =
      SylvesterMatrix P Q * Matrix.diagonal (fun c => η^colWeight c) := by
  ext i c
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, rowWeight, scaledSylvester,
    SylvesterMatrix, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq, colWeight]
  generalize rowOrder i = j
  induction j using @Fin.addCases 11 20 with
  | left s =>
      simp only [rowWeightOriginal, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      simpa only [ite_mul, zero_mul] using scaledEntry_mul η Q 7 20 s c hq
  | right s =>
      simp only [rowWeightOriginal, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      simpa only [ite_mul, zero_mul] using scaledEntry_mul η P 4 11 s c hp

private theorem rowWeight_low (i : Fin 31) (hi : (i : ℕ) < 11) : rowWeight i < 11 := by
  have h : ∀ j : Fin 31, (j : ℕ) < 11 → rowWeight j < 11 := by decide
  exact h i hi

theorem scaledSylvester_supported (η : R) (P Q : R[X])
    (hp : ∀ i, η^coeffWeight 4 i ∣ P.coeff i) (hq : ∀ i, η^coeffWeight 7 i ∣ Q.coeff i)
    (i c : Fin 31) (hi : (i : ℕ) < 11) (hc : 10 ≤ (c : ℕ)) :
    η ∣ scaledSylvester η P Q hp hq i c := by
  have hw := rowWeight_low i hi
  unfold rowWeight at hw
  unfold scaledSylvester
  generalize rowOrder i = j at hw ⊢
  induction j using @Fin.addCases 11 20 with
  | left s =>
      simp [rowWeightOriginal] at hw
      simpa only [Fin.addCases_left, Fin.addCases_right] using dvd_scaledEntry η Q 7 20 s c hq (by omega) hc
  | right s =>
      simp [rowWeightOriginal] at hw
      simpa only [Fin.addCases_left, Fin.addCases_right] using dvd_scaledEntry η P 4 11 s c hp (by omega) hc

theorem sylvester_scaling_det [IsDomain R] (η : R) (hη : η ≠ 0) (P Q : R[X])
    (hp : ∀ i, η^coeffWeight 4 i ∣ P.coeff i) (hq : ∀ i, η^coeffWeight 7 i ∣ Q.coeff i) :
    (SylvesterMatrix P Q).det = η^28 * (scaledSylvester η P Q hp hq).det := by
  have h := congrArg Matrix.det (sylvester_scaling η P Q hp hq)
  simp only [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum] at h
  have hc : (∑ c, colWeight c) = 275 := by decide
  have hr : (∑ i, rowWeight i) = 303 := by decide
  rw [hc, hr, show 303 = 28+275 by decide, pow_add, mul_right_comm] at h
  exact (mul_right_cancel₀ (pow_ne_zero _ hη) h).symm

/-- Each determinant term chooses a column at least 10 for one of the first eleven rows. -/
theorem dvd_det_of_supported (η : R) (M : Matrix (Fin 31) (Fin 31) R)
    (hs : ∀ (i c : Fin 31), (i : ℕ) < 11 → 10 ≤ (c : ℕ) → η ∣ M i c) : η ∣ M.det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  have hex : ∃ i : Fin 11, 10 ≤ (σ.symm (Fin.castLE (by decide : 11 ≤ 31) i) : ℕ) := by
    by_contra! h
    let f (i : Fin 11) : Fin 10 := ⟨_, h i⟩
    have hf : Function.Injective f := by
      intro i j hij
      have hj := congrArg Fin.val hij
      exact Fin.ext (congrArg (Fin.val : Fin 31 → ℕ) (σ.symm.injective (Fin.ext hj)))
    have hcard := Fintype.card_le_of_injective f hf
    simp at hcard
  obtain ⟨i, hi⟩ := hex
  let c := σ.symm (Fin.castLE (by decide : 11 ≤ 31) i)
  have hentry : η ∣ M (σ c) c := by
    apply hs
    · simp [c]
    · exact hi
  exact dvd_mul_of_dvd_right (hentry.trans (Finset.dvd_prod_of_mem
    (fun j => M (σ j) j) (Finset.mem_univ c))) _

end Sylvester

/-- Lemma 9.1 at thresholds 4 and 7, for the Mathlib Sylvester matrix of sizes 11 and 20. -/
theorem sylvester_valuation_4_7 {R : Type*} [CommRing R] [IsDomain R]
    (η : R) (hη : η ≠ 0) (P Q : R[X])
    (hp : ∀ i, η^(4-i) ∣ P.coeff i) (hq : ∀ i, η^(7-i) ∣ Q.coeff i)
    (hp4 : η ∣ P.coeff 4) (hq7 : η ∣ Q.coeff 7) :
    η^29 ∣ (Polynomial.sylvester P Q 11 20).det := by
  let hp' := Sylvester.coeffWeight_dvd η P 4 hp hp4
  let hq' := Sylvester.coeffWeight_dvd η Q 7 hq hq7
  obtain ⟨d, hd⟩ := Sylvester.dvd_det_of_supported η (Sylvester.scaledSylvester η P Q hp' hq')
    (Sylvester.scaledSylvester_supported η P Q hp' hq')
  have hdet := Sylvester.sylvester_scaling_det η hη P Q hp' hq'
  rw [hd, ← mul_assoc, ← pow_succ] at hdet
  have hscaled : η^29 ∣ (Sylvester.SylvesterMatrix P Q).det := ⟨d, hdet⟩
  rw [Sylvester.SylvesterMatrix, Matrix.det_permute, Matrix.det_transpose] at hscaled
  have hunit : IsUnit ((Equiv.Perm.sign Sylvester.rowOrder : ℤˣ) : R) := by
    exact (Equiv.Perm.sign Sylvester.rowOrder).isUnit.map (Int.castRingHom R)
  exact (hunit.dvd_mul_left).mp hscaled

end Sniep5
