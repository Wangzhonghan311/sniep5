module

public import Sniep5.CoreIdentities
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Sniep5

open Matrix Polynomial

def cycle5 {R : Type*} [Zero R] (d0 d1 d2 d3 d4 w0 w1 w2 w3 w4 : R) :
    Matrix (Fin 5) (Fin 5) R :=
  !![d0, w0, 0, 0, w4;
     w0, d1, w1, 0, 0;
     0, w1, d2, w2, 0;
     0, 0, w2, d3, w3;
     w4, 0, 0, w3, d4]

/-- Matchings contribute the squared weights. The two oriented full cycles contribute the last term. -/
theorem det_cycle5 {R : Type*} [CommRing R] (d0 d1 d2 d3 d4 w0 w1 w2 w3 w4 : R) :
    (cycle5 d0 d1 d2 d3 d4 w0 w1 w2 w3 w4).det =
      d0 * d1 * d2 * d3 * d4 -
      (w0 ^ 2 * d2 * d3 * d4 + w1 ^ 2 * d0 * d3 * d4 + w2 ^ 2 * d0 * d1 * d4 +
       w3 ^ 2 * d0 * d1 * d2 + w4 ^ 2 * d1 * d2 * d3) +
      (w0 ^ 2 * w2 ^ 2 * d4 + w0 ^ 2 * w3 ^ 2 * d2 + w1 ^ 2 * w3 ^ 2 * d0 +
       w1 ^ 2 * w4 ^ 2 * d3 + w2 ^ 2 * w4 ^ 2 * d1) + 2 * w0 * w1 * w2 * w3 * w4 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, cycle5]
  dsimp [Fin.succAbove, Fin.lt_def]
  simp
  ring

theorem charpoly_cycle5 (a b A B C D E : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    let W := Real.sqrt A * Real.sqrt B * Real.sqrt C * Real.sqrt D * Real.sqrt E
    (cycle5 a 0 0 b 0 (Real.sqrt A) (Real.sqrt B) (Real.sqrt C) (Real.sqrt D)
      (Real.sqrt E)).charpoly =
      X ^ 5 - Polynomial.C (a + b) * X ^ 4 +
      Polynomial.C (a*b - A-B-C-D-E) * X ^ 3 -
      Polynomial.C (-b*(A+E) - (a+b)*B - a*(C+D)) * X ^ 2 +
      Polynomial.C (A*C + A*D + B*D + B*E + C*E - a*b*B) * X -
      Polynomial.C (B*(a*D+b*E) + 2*W) := by
  dsimp only
  rw [Matrix.charpoly, show
    (cycle5 a 0 0 b 0 (Real.sqrt A) (Real.sqrt B) (Real.sqrt C) (Real.sqrt D)
      (Real.sqrt E)).charmatrix =
    cycle5 (X - Polynomial.C a) X X (X - Polynomial.C b) X
      (-Polynomial.C (Real.sqrt A)) (-Polynomial.C (Real.sqrt B))
      (-Polynomial.C (Real.sqrt C)) (-Polynomial.C (Real.sqrt D))
      (-Polynomial.C (Real.sqrt E)) by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.charmatrix, Matrix.scalar, Matrix.diagonal, cycle5]]
  rw [det_cycle5]
  simp only [even_two.neg_pow, ← map_pow, Real.sq_sqrt hA, Real.sq_sqrt hB,
    Real.sq_sqrt hC, Real.sq_sqrt hD, Real.sq_sqrt hE]
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
  ring

namespace BranchC

/-- The rational input relations and seven strict guards in §7.
`Y` denotes the manuscript's scalar (X), leaving `Polynomial.X` for the indeterminate. -/
structure Hypotheses (t e2 e3 e4 e5 j z p N B Y c0 : ℝ) : Prop where
  t_pos : 0 < t
  j_pos : 0 < j
  z_pos : 0 < z
  p_pos : 0 < p
  N_pos : 0 < N
  B_sub_N_pos : 0 < B - N
  X_pos : 0 < Y
  c0_pos : 0 < c0
  N_eq : N = j ^ 2 - z / 4
  p_eq : p = (t ^ 2 - z) / 4
  e2_eq : e2 = p - 3 * B - 2 * j * (j + t / 2)
  e3_eq : 4 * t * j * (j + t / 2) - 2 * t ^ 3 + 8 * t * e2 - 12 * e3 = (6*j+t)*z
  e4_eq : e4 = (B + j * (j + t / 2)) ^ 2 - z * (j + t / 2) ^ 2 / 4 - p * B + B ^ 2 - Y
  c0_eq : c0 = center t p B N Y
  H_zero : Hc t j z e5 B N Y = 0
  K_zero : Kc t p B N Y = 0

/-- The specified matrix with its five reconstructed edge weights. -/
noncomputable def realization (t j z N B c0 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let h := Real.sqrt z
  let a := (t + h) / 2
  let b := (t - h) / 2
  let L := j + h / 2
  let k := c0 - h / 2
  cycle5 a 0 0 b 0 (Real.sqrt (edgeA b k L h)) (Real.sqrt B)
    (Real.sqrt (edgeC a k L h)) (Real.sqrt (edgeD B N b k h)) (Real.sqrt (edgeE B N b k))

end BranchC
end Sniep5

namespace Sniep5

open Polynomial BranchC

noncomputable def BranchC.shiftedRealization (t u j z N B c0 : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  realization t j z N B c0 + u • (1 : Matrix (Fin 5) (Fin 5) ℝ)

theorem BranchC.shiftedRealization_charpoly (t u j z N B c0 : ℝ) :
    (shiftedRealization t u j z N B c0).charpoly =
      (realization t j z N B c0).charpoly.comp (X - Polynomial.C u) := by
  have hmatrix : shiftedRealization t u j z N B c0 =
      realization t j z N B c0 - Matrix.scalar (Fin 5) (-u) := by
    ext i l
    by_cases hil : i = l <;>
      simp [shiftedRealization, Matrix.scalar, Matrix.diagonal, hil, sub_eq_add_neg]
  rw [hmatrix, Matrix.charpoly_sub_scalar, map_neg, ← sub_eq_add_neg]

/-- Independent sufficiency for the rational Branch C test in §7. -/
theorem branchC_sufficiency (t u e2 e3 e4 e5 j z p N B Y c0 : ℝ)
    (input : BranchC.Hypotheses t e2 e3 e4 e5 j z p N B Y c0) :
    let h := Real.sqrt z
    let a := (t + h) / 2
    let b := (t - h) / 2
    let L := j + h / 2
    let k := c0 - h / 2
    let R := k * (k + h)
    let A := edgeA b k L h
    let C := edgeC a k L h
    let D := edgeD B N b k h
    let E := edgeE B N b k
    let M := realization t j z N B c0
    0 < h ∧ h < t ∧ 0 < k ∧ k < b ∧ 0 < R ∧
      0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧ 0 < E ∧
      M.IsSymm ∧ (∀ i l, 0 ≤ M i l) ∧
      (0 ≤ u → ∀ i l, 0 ≤ shiftedRealization t u j z N B c0 i l) ∧
      M.charpoly = X ^ 5 - Polynomial.C t * X ^ 4 + Polynomial.C e2 * X ^ 3 -
        Polynomial.C e3 * X ^ 2 + Polynomial.C e4 * X - Polynomial.C e5 := by
  let h := Real.sqrt z
  let a := (t + h) / 2
  let b := (t - h) / 2
  let L := j + h / 2
  let k := c0 - h / 2
  let R := k * (k + h)
  let A := edgeA b k L h
  let C := edgeC a k L h
  let D := edgeD B N b k h
  let E := edgeE B N b k
  let W := Real.sqrt A * Real.sqrt B * Real.sqrt C * Real.sqrt D * Real.sqrt E
  have ht := input.t_pos
  have hj := input.j_pos
  have hc0 := input.c0_pos
  have hp := input.p_pos
  have hN := input.N_pos
  have hY := input.X_pos
  have hBN := input.B_sub_N_pos
  have hB : 0 < B := by linarith
  have hg : 0 < g B N Y := by unfold g; positivity
  have hJ : 0 < J B N Y := by rw [J_decomposition]; positivity
  have hh : 0 < h := Real.sqrt_pos.2 input.z_pos
  have hhz : h ^ 2 = z := Real.sq_sqrt input.z_pos.le
  have hht : h < t := by
    have hs : h ^ 2 < t ^ 2 := by linarith [input.p_eq]
    exact lt_of_pow_lt_pow_left₀ (n := 2) ht.le hs
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; linarith
  have hab : a = b + h := by dsimp [a, b]; ring
  have htrace : t = 2 * b + h := by dsimp [b]; ring
  have habp : p = (b + h) * b := by dsimp [b]; nlinarith [input.p_eq]
  have hNL : N = L * (L - h) := by dsimp [L]; nlinarith [input.N_eq]
  have hL : 0 < L := by dsimp [L]; positivity
  have hLh : 0 < L - h := pos_of_mul_pos_right (hNL ▸ hN) hL.le
  have hcenter := input.c0_eq
  have hs : b - k = p * J B N Y / (t * g B N Y) := by
    dsimp [center] at hcenter
    dsimp [b, k]
    linarith
  have hkb : k < b := sub_pos.mp (hs ▸ (by positivity :
    0 < p * J B N Y / (t * g B N Y)))
  have hR : R = reconstructedR p B N Y := by
    have hK := reconstruction_K_identity t z p B N Y ht.ne' hg.ne' input.p_eq
    rw [← hcenter, input.K_zero, mul_zero, zero_div] at hK
    dsimp [R, k]
    nlinarith
  have hRpos : 0 < R := by rw [hR]; unfold reconstructedR; positivity
  have hkh : 0 < k + h := by dsimp [k]; linarith
  have hk : 0 < k := pos_of_mul_pos_left hRpos hkh.le
  have hA : 0 < A := by dsimp [A, edgeA]; positivity
  have hC : 0 < C := by dsimp [C, edgeC]; positivity
  have hE : 0 < E := by
    have hm := e_margin t z p B N Y ht.ne' hg.ne' (by positivity) input.p_eq
    rw [← hcenter, ← hR, ← hhz] at hm
    have he := e_guard_identity b h k B N hk.ne' hkh.ne'
    have hc : k + h / 2 = c0 := by dsimp [k]; ring
    rw [hc, ← htrace] at he
    change R * (E - (b + h) * N / (k + h)) = _ at he
    rw [hm] at he
    have hmpos : 0 < N * p * (B - N) / (B + N) := by positivity
    have hdiff := pos_of_mul_pos_right (he ▸ hmpos) hRpos.le
    have hbase : 0 < (b + h) * N / (k + h) := by positivity
    linarith
  have hD : 0 < D := by
    have hle : E ≤ D := by
      dsimp [D, E, edgeD, edgeE]
      have hq := div_le_div_of_nonneg_left (by positivity : 0 ≤ N * (b - k)) hk
        (by linarith : k ≤ k + h)
      linarith
    exact hE.trans_le hle
  have hK : p * J B N Y ^ 2 = 2 * B * Y * t ^ 2 * g B N Y := by
    exact sub_eq_zero.mp input.K_zero
  have hYR : Y * R = N ^ 2 * (b - k) ^ 2 := by
    rw [hR, hs, reconstructedR]
    field_simp
    linear_combination -hK
  have htk := second_elimination b h k N Y hN.ne' hYR
  change (2*b+h)*k = b^2 - (Y-N^2)*R/N^2 at htk
  rw [← htrace] at htk
  have htk' : t * k = b ^ 2 - 2 * B * p * (Y - N ^ 2) / g B N Y := by
    rw [htk, hR, reconstructedR]
    field_simp
  have htk'' : (t * k - b ^ 2) * g B N Y = -2 * B * p * (Y - N ^ 2) := by
    field_simp at htk'
    linear_combination htk'
  have hRg : R * g B N Y = 2 * B * N ^ 2 * p :=
    (eq_div_iff hg.ne').1 hR
  have hDE : D * E * R = B * p * N := by
    have hres := product_residual b h k B N Y hk.ne' hkh.ne' hYR
    rw [← habp, ← htrace] at hres
    change D * E * R - B * p * N =
      (B ^ 2 + Y + 2 * B * N) * R - B * N * (t * k + b * (b + 2 * h)) at hres
    have hbr := product_bracket B N Y
    unfold J at hbr
    apply mul_right_cancel₀ hg.ne'
    linear_combination g B N Y * hres + (B ^ 2 + Y + 2 * B * N) * hRg -
      B * N * htk'' + B * N * p * hbr +
      2 * B * N * g B N Y * habp
  have hAC : A * C = p * (k + L) ^ 2 * N / R := by
    rw [show C = edgeC (b + h) k L h by rw [← hab]]
    have hc := cycle_product_ac (b + h) b h k L hk.ne' hkh.ne'
    rw [← habp, ← hNL] at hc
    exact hc
  have hW : W = B * p * (k + L) * N / R := by
    have hWpos : 0 < W := by dsimp [W]; positivity
    have htarget : 0 < B * p * (k + L) * N / R := by positivity
    have hsq : W ^ 2 = (B * p * (k + L) * N / R) ^ 2 := by
      dsimp only [W]
      simp only [mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le, Real.sq_sqrt hC.le,
        Real.sq_sqrt hD.le, Real.sq_sqrt hE.le]
      rw [show A * B * C * D * E = (A * C) * B * (D * E) by ring, hAC,
        (eq_div_iff hRpos.ne').2 hDE]
      ring
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (by linarith)
  have hleft : A + E = B + (L - h) * (L + b) := by
    simpa only [A, E, hNL] using flow_sum_left b h k L B hk.ne'
  have hright : C + D = B + L * (L + b) := by
    simpa only [C, D, hab, hNL] using flow_sum_right b h k L B hkh.ne'
  have hv : j + t / 2 = L + b := by dsimp [L, b]; ring
  have hj' : j = L - h / 2 := by dsimp [L]; ring
  have ht' : t = a + b := by dsimp [a, b]; ring
  have he2 : a*b - A-B-C-D-E = e2 := by
    rw [show a*b - A-B-C-D-E = a*b - (A+E) - B - (C+D) by ring,
      hleft, hright, input.e2_eq, hv, hj', hab, habp]
    exact center_e2 b h L B
  have he3 : -b*(A+E) - (a+b)*B - a*(C+D) = e3 := by
    have hcalc := center_e3 b h L B
    dsimp at hcalc
    rw [hleft, hright, ← ht', hab, htrace]
    have hgiven := input.e3_eq
    rw [hv, hj', input.e2_eq, hv, hj', ← hhz, htrace, habp] at hgiven
    linear_combination (hgiven - hcalc) / 12
  have he4 : A*C + A*D + B*D + B*E + C*E - a*b*B = e4 := by
    have hX : (B-D)*(B-E) = Y := by
      apply mul_right_cancel₀ hRpos.ne'
      rw [hYR]
      exact edge_difference_product b h k B N hk.ne' hkh.ne'
    rw [show A*C + A*D + B*D + B*E + C*E - a*b*B =
      (A+E)*(C+D) - (B-D)*(B-E) - a*b*B + B^2 by ring,
      hX, hleft, hright, input.e4_eq, ← hhz, hv, hj', hab, ← habp]
    exact center_e4 b h L B p Y
  have he5 : B*(a*D+b*E) + 2*W = e5 := by
    have hpre := center_e5_pre_elimination b h k L B N hk.ne' hkh.ne'
    dsimp only at hpre
    rw [← habp, ← hab, ← ht'] at hpre
    change (B * (a * D + b * E) + 2 * (B * p * (k + L) * N / R) -
      B * t * (B + N)) * R = B * N * (2 * p * L - b ^ 2 * h - h ^ 2 * k) at hpre
    rw [← hW, hR] at hpre
    have helim := center_e5_elimination t j h b k L p B N Y
      (B * (a * D + b * E) + 2 * W) hg.ne' hB.ne' hp.ne' hN.ne' rfl hpre htk'
      (habp.trans (mul_comm _ _)) htrace
    rw [hhz] at helim
    have hgiven := input.H_zero
    unfold Hc at helim hgiven
    apply mul_left_cancel₀ (mul_ne_zero ht.ne' hN.ne')
    linear_combination helim - hgiven
  have hM : realization t j z N B c0 =
      cycle5 a 0 0 b 0 (Real.sqrt A) (Real.sqrt B) (Real.sqrt C) (Real.sqrt D) (Real.sqrt E) :=
    rfl
  have hsymm : (realization t j z N B c0).IsSymm := by
    rw [hM]
    ext i l
    fin_cases i <;> fin_cases l <;> rfl
  have hnonneg : ∀ i l, 0 ≤ realization t j z N B c0 i l := by
    rw [hM]
    intro i l
    fin_cases i <;> fin_cases l <;> simp [cycle5, ha.le, hb.le]
  refine ⟨hh, hht, hk, hkb, hRpos, hA, hB, hC, hD, hE, hsymm, hnonneg, ?_, ?_⟩
  · intro hu i l
    have hi : 0 ≤ (1 : Matrix (Fin 5) (Fin 5) ℝ) i l := by
      by_cases hil : i = l <;> simp [Matrix.one_apply, hil]
    exact add_nonneg (hnonneg i l) (mul_nonneg hu hi)
  · rw [hM, charpoly_cycle5 a b A B C D E hA.le hB.le hC.le hD.le hE.le]
    rw [he2, he3, he4, he5, ← ht']

end Sniep5
