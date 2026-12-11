module

public import Sniep5.Spectrum
import Sniep5.HPatternExclusion
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

namespace Sniep5

open Matrix
open scoped BigOperators

local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ

private theorem antitone_of_ordered {lam : Spec5} (h : IsOrdered5 lam) : Antitone lam := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

private theorem orthogonal_dot {Q : Mat} (hQ : Qᵀ * Q = 1) (x y : Spec5) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
  rw [← vecMul_transpose Q x, ← dotProduct_mulVec,
    mulVec_mulVec, hQ, one_mulVec]

private theorem rayleigh_diagonalization {M Q : Mat} {lam : Spec5}
    (hM : M = Qᵀ * diagonal lam * Q) (x : Spec5) :
    x ⬝ᵥ (M *ᵥ x) = ∑ i, lam i * (Q *ᵥ x) i ^ 2 := by
  rw [hM, mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem rayleigh_le {M Q : Mat} {lam : Spec5} {t : ℝ}
    (hQ : Qᵀ * Q = 1) (hM : M = Qᵀ * diagonal lam * Q) (x : Spec5)
    (ht : ∀ i, (Q *ᵥ x) i ≠ 0 → lam i ≤ t) :
    x ⬝ᵥ (M *ᵥ x) ≤ t * (x ⬝ᵥ x) := by
  rw [rayleigh_diagonalization hM, ← orthogonal_dot hQ x x, dotProduct, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : (Q *ᵥ x) i = 0
  · simp [hi]
  · simpa only [pow_two] using mul_le_mul_of_nonneg_right (ht i hi) (sq_nonneg ((Q *ᵥ x) i))

private theorem le_rayleigh {M Q : Mat} {lam : Spec5} {t : ℝ}
    (hQ : Qᵀ * Q = 1) (hM : M = Qᵀ * diagonal lam * Q) (x : Spec5)
    (ht : ∀ i, t ≤ lam i) :
    t * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  rw [rayleigh_diagonalization hM, ← orthogonal_dot hQ x x, dotProduct, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (ht i) (sq_nonneg ((Q *ᵥ x) i))

private theorem eigenvector_of_diagonalization {M Q : Mat} {lam : Spec5}
    (hQ : Qᵀ * Q = 1) (hM : M = Qᵀ * diagonal lam * Q) (k : Fin 5) :
    M *ᵥ (Qᵀ *ᵥ Pi.single k 1) = lam k • (Qᵀ *ᵥ Pi.single k 1) := by
  have hback : Q *ᵥ (Qᵀ *ᵥ Pi.single k 1) = Pi.single k 1 := by
    rw [mulVec_mulVec, mul_eq_one_comm.mp hQ, one_mulVec]
  rw [hM, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hback, diagonal_mulVec_single,
    ← mulVec_smul]
  congr 1
  ext i
  by_cases hi : i = k <;> simp [hi]

/-- Replacing a mixed-sign vector by its entrywise absolute value strictly
increases the quadratic form of an entrywise positive matrix. -/
private theorem rayleigh_lt_abs {M : Mat} (hpos : ∀ i j, 0 < M i j) (v : Spec5)
    {i j : Fin 5} (hi : 0 < v i) (hj : v j < 0) :
    v ⬝ᵥ (M *ᵥ v) < (fun k => |v k|) ⬝ᵥ (M *ᵥ fun k => |v k|) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  have hle (a b : Fin 5) : v a * (M a b * v b) ≤ |v a| * (M a b * |v b|) := by
    simpa only [abs_mul, abs_of_pos (hpos a b)] using le_abs_self (v a * (M a b * v b))
  apply Finset.sum_lt_sum
  · exact fun a _ => Finset.sum_le_sum fun b _ => hle a b
  · refine ⟨i, Finset.mem_univ _, Finset.sum_lt_sum (fun b _ => hle i b) ?_⟩
    exact ⟨j, Finset.mem_univ _,
      (mul_neg_of_pos_of_neg hi (mul_neg_of_pos_of_neg (hpos i j) hj)).trans
        (mul_pos (abs_pos.mpr hi.ne') (mul_pos (hpos i j) (abs_pos.mpr hj.ne)))⟩

/-- A nonzero top eigenvector has no mixed signs and can be oriented
to be strictly positive. -/
private theorem positive_top_eigenvector {M Q : Mat} {lam : Spec5}
    (hpos : ∀ i j, 0 < M i j) (hQ : Qᵀ * Q = 1)
    (hM : M = Qᵀ * diagonal lam * Q) (ho : Antitone lam) (v : Spec5) (hv : v ≠ 0)
    (heig : M *ᵥ v = lam 0 • v) : ∃ p : Spec5, (∀ i, 0 < p i) ∧ (p = v ∨ p = -v) := by
  have habs : (fun k => |v k|) ⬝ᵥ (fun k => |v k|) = v ⬝ᵥ v := by
    simp [dotProduct, ← sq, sq_abs]
  have hnot (i j : Fin 5) (hi : 0 < v i) (hj : v j < 0) : False := by
    have hlt := rayleigh_lt_abs hpos v hi hj
    have hle := rayleigh_le hQ hM (fun k => |v k|) (fun k _ => ho (Fin.zero_le k))
    rw [habs] at hle
    rw [heig, dotProduct_smul, smul_eq_mul] at hlt
    exact (not_lt_of_ge hle) hlt
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  change v k ≠ 0 at hk
  have strict (p : Spec5) (hn : ∀ i, 0 ≤ p i) (hp : 0 < p k)
      (he : M *ᵥ p = lam 0 • p) (i : Fin 5) : 0 < p i := by
    have hm : 0 < (M *ᵥ p) i := by
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hpos i j).le (hn j))
        ⟨k, Finset.mem_univ _, mul_pos (hpos i k) hp⟩
    by_contra! hi
    simp [he, le_antisymm hi (hn i)] at hm
  rcases lt_or_gt_of_ne hk with hn | hp
  · refine ⟨-v, strict (-v) (fun i => ?_) (by simpa using hn) ?_, Or.inr rfl⟩
    · simpa using le_of_not_gt (fun hi => hnot i k hi hn)
    · rw [mulVec_neg, heig, smul_neg]
  · exact ⟨v, strict v (fun i => le_of_not_gt (hnot k i hp)) hp heig, Or.inl rfl⟩

private theorem exists_positive_small_support (u p : Spec5) (hu : u ≠ 0)
    (hp : ∀ i, 0 < p i) (hort : u ⬝ᵥ p = 0) :
    ∃ v : Spec5, (v = u ∨ v = -u) ∧
      (Finset.univ.filter fun i => 0 < v i).Nonempty ∧
      (Finset.univ.filter fun i => 0 < v i).card ≤ 2 := by
  classical
  have has_pos (x : Spec5) (hx : x ≠ 0) (hxp : x ⬝ᵥ p = 0) :
      (Finset.univ.filter fun i => 0 < x i).Nonempty := by
    by_contra h
    have hn (i : Fin 5) : x i ≤ 0 :=
      le_of_not_gt fun hi => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    have hlt : x ⬝ᵥ p < 0 := by
      change (∑ j, x j * p j) < 0
      rw [← Finset.sum_const_zero]
      exact Finset.sum_lt_sum (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hn j) (hp j).le)
        ⟨i, Finset.mem_univ _, mul_neg_of_neg_of_pos (lt_of_le_of_ne (hn i) hi) (hp i)⟩
    exact (ne_of_lt hlt) hxp
  let P := Finset.univ.filter fun i => 0 < u i
  let N := Finset.univ.filter fun i => 0 < (-u) i
  have hd : Disjoint P N := by
    apply Finset.disjoint_left.mpr
    intro i hi hn
    have hp' := (Finset.mem_filter.mp hi).2
    have hn' := (Finset.mem_filter.mp hn).2
    change 0 < -u i at hn'
    exact (not_lt_of_ge hp'.le) (neg_pos.mp hn')
  have hc := (P ∪ N).card_le_univ
  rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at hc
  by_cases hP : P.card ≤ 2
  · exact ⟨u, Or.inl rfl, has_pos u hu hort, hP⟩
  · refine ⟨-u, Or.inr rfl, has_pos (-u) (neg_ne_zero.mpr hu) (by simp [hort]), ?_⟩
    change N.card ≤ 2
    omega

/-- Pad the support to a pair, so a singleton uses the same two-coordinate
argument as a vector supported on two indices. -/
private theorem exists_pair_of_small_support {s : Finset (Fin 5)} (hne : s.Nonempty)
    (hc : s.card ≤ 2) : ∃ i j, i ≠ j ∧ s ⊆ ({i, j} : Finset (Fin 5)) := by
  have hpos := hne.card_pos
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with h | h
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨j, hij⟩ := exists_ne i
    exact ⟨i, j, hij.symm, by simp⟩
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h
    exact ⟨i, j, hij, Finset.Subset.rfl⟩

private theorem rayleigh_positive_part {M : Mat} (hn : ∀ i j, 0 ≤ M i j)
    (v : Spec5) {t : ℝ} (hv : M *ᵥ v = t • v) :
    let w : Spec5 := fun i => max (v i) 0
    t * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w) := by
  let w : Spec5 := fun i => max (v i) 0
  change t * (w ⬝ᵥ w) ≤ _
  change t * (∑ i, w i * w i) ≤ ∑ i, w i * (M *ᵥ w) i
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : 0 < v i
  · have hw : (M *ᵥ v) i ≤ (M *ᵥ w) i := by
      change (∑ j, M i j * v j) ≤ ∑ j, M i j * w j
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (le_max_left (v j) 0) (hn i j)
    rw [hv] at hw
    change t * v i ≤ _ at hw
    simpa [w, max_eq_left hi.le, mul_left_comm] using
      mul_le_mul_of_nonneg_left hw hi.le
  · simp [w, max_eq_right (le_of_not_gt hi)]

private def twoCoordinates (i j : Fin 5) (a b : ℝ) : Spec5 :=
  Pi.single i a + Pi.single j b

private theorem dot_twoCoordinates (x : Spec5) (i j : Fin 5) (a b : ℝ) :
    twoCoordinates i j a b ⬝ᵥ x = a * x i + b * x j := by
  simp [twoCoordinates, add_dotProduct, single_dotProduct]

/-- Two perpendicular vectors of equal length in a coordinate plane give,
after adding their quadratic forms, the trace of that principal block. -/
private theorem two_coordinate_bound {M : Mat} (hn : ∀ i, 0 ≤ M i i)
    {w : Spec5} (hw : w ≠ 0) {i j : Fin 5} (hij : i ≠ j)
    (hsupp : ∀ k, k ≠ i → k ≠ j → w k = 0) {t s : ℝ}
    (hupper : t * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w))
    (hlower : ∀ x : Spec5, s * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)) :
    t + s ≤ M.trace := by
  classical
  let a := w i
  let b := w j
  let z := twoCoordinates i j (-b) a
  have hw' : w = twoCoordinates i j a b := by
    ext k
    by_cases hki : k = i
    · subst k
      simp [twoCoordinates, a, hij]
    by_cases hkj : k = j
    · subst k
      simp [twoCoordinates, b, hij.symm]
    simp [twoCoordinates, hki, hkj, hsupp k hki hkj]
  have norm (a b : ℝ) :
      twoCoordinates i j a b ⬝ᵥ twoCoordinates i j a b = a ^ 2 + b ^ 2 := by
    rw [dot_twoCoordinates]
    simp [twoCoordinates, hij, hij.symm, pow_two]
  have form (a b : ℝ) :
      twoCoordinates i j a b ⬝ᵥ (M *ᵥ twoCoordinates i j a b) =
        a * (a * M i i + b * M i j) + b * (a * M j i + b * M j j) := by
    rw [dot_twoCoordinates]
    simp [twoCoordinates, mulVec_add, mulVec_single, col_apply, smul_eq_mul]
  have hnorm : 0 < w ⬝ᵥ w := by simpa using dotProduct_self_star_pos_iff.mpr hw
  have hz := hlower z
  rw [hw', norm] at hnorm
  rw [hw', norm, form] at hupper
  dsimp only [z] at hz
  rw [norm, form] at hz
  have hpair : t + s ≤ M i i + M j j := by
    apply le_of_mul_le_mul_right _ hnorm
    linear_combination hupper + hz
  apply hpair.trans
  simpa [Finset.sum_pair hij, Matrix.trace] using
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset (Fin 5))) (fun k _ _ => hn k))

private theorem mcdonald_neumann_positive {M : Mat} {mu : Spec5}
    (hs : M.IsSymm) (hp : ∀ i j, 0 < M i j) (hmu : HasSpectrum5 M mu)
    (ho : IsOrdered5 mu) : mu 1 + mu 4 ≤ M.trace := by
  classical
  obtain ⟨Q, hQ, hM⟩ := hmu.orthogonal_diagonalization hs
  have hQt := mul_eq_one_comm.mp hQ
  have hanti := antitone_of_ordered ho
  let v : Spec5 := Qᵀ *ᵥ Pi.single (0 : Fin 5) 1
  let u : Spec5 := Qᵀ *ᵥ Pi.single (1 : Fin 5) 1
  have nonzero (k : Fin 5) : Qᵀ *ᵥ (Pi.single k 1 : Spec5) ≠ 0 := by
    intro h
    have hback : Q *ᵥ (Qᵀ *ᵥ (Pi.single k 1 : Spec5)) = Pi.single k 1 := by
      rw [mulVec_mulVec, hQt, one_mulVec]
    rw [h, mulVec_zero] at hback
    have hz := congrFun hback k
    simp at hz
  obtain ⟨p, hp', hsign⟩ :=
    positive_top_eigenvector hp hQ hM hanti v (nonzero 0) (eigenvector_of_diagonalization hQ hM 0)
  have huv : u ⬝ᵥ v = 0 := by
    rw [show u ⬝ᵥ v = Pi.single (1 : Fin 5) 1 ⬝ᵥ Pi.single (0 : Fin 5) 1 from
      orthogonal_dot (by simpa using hQt) _ _]
    norm_num [single_dotProduct, Pi.single_apply]
  have hup : u ⬝ᵥ p = 0 := by rcases hsign with rfl | rfl <;> simp [huv]
  obtain ⟨x, hx, hne, hc⟩ := exists_positive_small_support u p (nonzero 1) hp' hup
  have he : M *ᵥ x = mu 1 • x := by
    have hu' : M *ᵥ u = mu 1 • u := eigenvector_of_diagonalization hQ hM 1
    rcases hx with rfl | rfl <;> simp [hu', mulVec_neg]
  let w : Spec5 := fun i => max (x i) 0
  have hw : w ≠ 0 := by
    obtain ⟨k, hk⟩ := hne
    have hpos := (Finset.mem_filter.mp hk).2
    intro h
    have hk' : 0 < w k := hpos.trans_le (le_max_left _ _)
    simp [h] at hk'
  obtain ⟨i, j, hij, hsupp⟩ := exists_pair_of_small_support hne hc
  refine two_coordinate_bound (fun k => (hp k k).le) hw hij ?_
    (rayleigh_positive_part (fun i j => (hp i j).le) x he) ?_
  · intro k hki hkj
    apply max_eq_right
    apply le_of_not_gt
    intro hk
    have := hsupp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
    simp [hki, hkj] at this
  · intro y
    exact le_rayleigh hQ hM y (fun k => hanti (Fin.le_last k))

private theorem exists_ordered_spectrum (M : Mat) (hs : M.IsSymm) :
    ∃ mu : Spec5, IsOrdered5 mu ∧ HasSpectrum5 M mu := by
  let H : M.IsHermitian := isHermitian_iff_isSymm.mpr hs
  let e : Fin (Fintype.card (Fin 5)) ≃ Fin 5 := Fintype.equivOfCardEq (Fintype.card_fin 5)
  let k := finCongr (Fintype.card_fin 5).symm
  let mu : Spec5 := fun i => H.eigenvalues₀ (k i)
  have hm : Antitone mu := H.eigenvalues₀_antitone.comp_monotone (fun _ _ hij => hij)
  have he (i : Fin 5) : H.eigenvalues ((k.trans e) i) = mu i := by
    change H.eigenvalues₀ (e.symm (e (k i))) = _
    simp [mu]
  refine ⟨mu, ⟨hm (by decide), hm (by decide), hm (by decide), hm (by decide)⟩, ?_⟩
  rw [HasSpectrum5, H.charpoly_eq, spectrumPolynomial]
  exact (Fintype.prod_equiv (k.trans e) _ _ (fun i => by rw [he]; rfl)).symm

/-- Eigenvalue monotonicity under quadratic form domination. The bottom
eigenspace of the upper matrix would otherwise give one too many directions
strictly below the threshold for the lower matrix. -/
private theorem eigenvalues_le_of_rayleigh_le {A B : Mat} {lam mu : Spec5}
    (hA : A.IsSymm) (hB : B.IsSymm) (hsa : HasSpectrum5 A lam) (hsb : HasSpectrum5 B mu)
    (hla : IsOrdered5 lam) (hmu : IsOrdered5 mu)
    (hle : ∀ x : Spec5, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) (k : Fin 5) :
    lam k ≤ mu k := by
  classical
  by_contra! hlt
  obtain ⟨Q, hQ, hQA⟩ := hsa.orthogonal_diagonalization hA
  obtain ⟨R, hR, hRB⟩ := hsb.orthogonal_diagonalization hB
  let T := Finset.univ.filter fun i : Fin 5 => k ≤ i
  have hk : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  let E : Matrix (Fin 5) T ℝ := Matrix.of fun i j => if i = (j : Fin 5) then 1 else 0
  have hin (x : T → ℝ) (j : T) : (E *ᵥ x) j = x j := by
    simp only [E, Matrix.mulVec, dotProduct, Matrix.of_apply]
    simp
  have hout (x : T → ℝ) (i : Fin 5) (hi : i ∉ T) : (E *ᵥ x) i = 0 := by
    have hne (j : T) : i ≠ (j : Fin 5) := fun he => hi (he.symm ▸ j.property)
    simp [E, Matrix.mulVec, dotProduct, hne]
  have hslots (i : Fin 5) (hi : i ∉ T.erase k) : lam k ≤ lam i := by
    apply antitone_of_ordered hla
    by_contra! hki
    exact hi (Finset.mem_erase.mpr ⟨ne_of_gt hki,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki.le⟩⟩)
  have hdim := card_le_of_rayleigh_lt_of_diagonalization hQ hQA (T.erase k) hslots (Rᵀ * E) (by
    intro x hx
    let y := (Rᵀ * E) *ᵥ x
    change y ⬝ᵥ (A *ᵥ y) < lam k * (y ⬝ᵥ y)
    have hy : R *ᵥ y = E *ᵥ x := by
      dsimp only [y]
      rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_eq_one_comm.mp hR, Matrix.one_mul]
    have hyne : y ≠ 0 := by
      intro hz
      apply hx
      funext j
      have hj := hin x j
      rw [← hy, hz, mulVec_zero] at hj
      exact hj.symm
    have hnorm : 0 < y ⬝ᵥ y := by simpa using dotProduct_self_star_pos_iff.mpr hyne
    have hupper := rayleigh_le hR hRB y (t := mu k) (by
      intro i hi
      have hiT : i ∈ T := by
        by_contra hnot
        exact hi ((congrFun hy i).trans (hout x i hnot))
      exact (antitone_of_ordered hmu) (Finset.mem_filter.mp hiT).2)
    exact ((hle y).trans hupper).trans_lt (mul_lt_mul_of_pos_right hlt hnorm))
  rw [Fintype.card_coe, Finset.card_erase_of_mem hk] at hdim
  have := Finset.card_pos.mpr ⟨k, hk⟩
  omega

/-- The McDonald–Neumann inequality for all symmetric nonnegative matrices
of order five, including reducible matrices. -/
theorem mcdonald_neumann_ineq_proved (A : Matrix (Fin 5) (Fin 5) ℝ) (lam : Spec5)
    (hA : IsSymmNonneg5 A) (hspec : HasSpectrum5 A lam) (horder : IsOrdered5 lam) :
    lam 1 + lam 4 ≤ A.trace := by
  have bound (eps : ℝ) (heps : 0 < eps) : lam 1 + lam 4 ≤ A.trace + 5 * eps := by
    let J : Mat := Matrix.of fun _ _ => 1
    let M := A + eps • J
    have hs : M.IsSymm := hA.1.add ((show J.IsSymm from rfl).smul eps)
    have hp (i j : Fin 5) : 0 < M i j := by
      change 0 < A i j + eps * 1
      simpa only [mul_one] using add_pos_of_nonneg_of_pos (hA.2 i j) heps
    obtain ⟨mu, hmu, hm⟩ := exists_ordered_spectrum M hs
    have hform (x : Spec5) : x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
      have hJ : x ⬝ᵥ (J *ᵥ x) = (∑ i, x i) ^ 2 := by
        simp [J, mulVec, dotProduct, ← Finset.sum_mul, pow_two]
      change x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ ((A + eps • J) *ᵥ x)
      rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, hJ]
      exact le_add_of_nonneg_right (mul_nonneg heps.le (sq_nonneg _))
    have hcompare := eigenvalues_le_of_rayleigh_le hA.1 hs hspec hm horder hmu hform
    have htrace : M.trace = A.trace + 5 * eps := by
      rw [show M = A + eps • J from rfl, Matrix.trace_add]
      simp [J, Matrix.trace, smul_eq_mul, mul_comm]
    calc
      lam 1 + lam 4 ≤ mu 1 + mu 4 := add_le_add (hcompare 1) (hcompare 4)
      _ ≤ M.trace := mcdonald_neumann_positive hs hp hm hmu
      _ = A.trace + 5 * eps := htrace
  by_contra! hlt
  let eps := (lam 1 + lam 4 - A.trace) / 10
  have heps : 0 < eps := div_pos (sub_pos.mpr hlt) (by norm_num)
  have h := bound eps heps
  dsimp [eps] at h
  linarith

end Sniep5
