module

public import Sniep5.Fiedler
import Sniep5.McDonaldNeumann
import Sniep5.SecondOrderPositivity

@[expose] public section

namespace Sniep5

open Matrix Polynomial

private theorem trace_cube_eq {A : Matrix (Fin 5) (Fin 5) ℝ} {lam : Spec5}
    (hspec : HasSpectrum5 A lam) (hsymm : A.IsSymm) :
    (A ^ 3).trace = ∑ i, lam i ^ 3 := by
  obtain ⟨Q, hQ, rfl⟩ := hspec.orthogonal_diagonalization hsymm
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hpow (n : ℕ) : (Qᵀ * diagonal lam * Q) ^ n = Qᵀ * diagonal lam ^ n * Q := by
    induction n with
    | zero => simp [hQ]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [mul_assoc]
      rw [← mul_assoc Q Qᵀ, hQQ, one_mul]
  rw [hpow, mul_assoc, trace_mul_comm, mul_assoc (diagonal lam ^ 3), hQQ, mul_one,
    diagonal_pow, trace_diagonal]
  rfl

private theorem trace_cube_nonneg {A : Matrix (Fin 5) (Fin 5) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : 0 ≤ (A ^ 3).trace := by
  simp only [Matrix.trace, pow_succ, pow_zero, one_mul, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hA k j)) (hA j i)

open Fiedler in
private theorem realizable_of_third_nonpos {lam : Spec5} (ho : IsOrdered5 lam)
    (hp : PerronCondition lam) (ht : trace5 lam = 0) (h15 : lam 1 + lam 4 ≤ 0)
    (h2 : lam 2 ≤ 0) : RealizableSpec5 lam := by
  obtain ⟨h01, h12, h23, h34⟩ := ho
  have h04 := hp.2
  rw [trace5_eq] at ht
  by_cases h1 : lam 1 ≤ 0
  · apply (one_positive (lam 0) [lam 1, lam 2, lam 3, lam 4]
      (by simpa using ⟨h1, h2, h23.trans h2, h34.trans (h23.trans h2)⟩)
      (by simp; linarith)).realizes
    simp [spectrumPolynomial, Fin.prod_univ_succ]
  · let a := -(lam 2 + lam 3)
    let b := -lam 4
    have A := one_positive a [lam 2, lam 3] (by simp [h2, h23.trans h2])
      (by simp [a])
    have B := one_positive b [lam 4] (by simpa using h34.trans (h23.trans h2))
      (by simp [b])
    apply (couple A B (p := lam 0) (q := lam 1) (by dsimp [a]; linarith)
      (by dsimp [a]; linarith) (by dsimp [b]; linarith) h04
      (by dsimp [a, b]; linarith)).realizes
    simp only [factors_cons, factors_nil, mul_one, spectrumPolynomial, Fin.prod_univ_five]
    ring

/-- The bisymmetric construction of Somphotphisut and Wiboonton (Theorem 3.2,
arXiv:1704.06745), in coordinates with the reflected pairs at the ends.
The edge of weight d joins the outer pair. The central vertex meets both pairs. -/
private def bisymmetric5 (d p x y : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, p, x, 0, d;
     p, 0, y, 0, 0;
     x, y, 0, y, x;
     0, 0, y, 0, p;
     d, 0, x, p, 0]

/-- The quadratic and cubic factors come from the odd and even subspaces. -/
private theorem bisymmetric5_charpoly (d p x y : ℝ) :
    (bisymmetric5 d p x y).charpoly =
      ((X + C d) * X - C (p ^ 2)) *
        ((X - C d) * X ^ 2 - C (p ^ 2 + 2 * (x ^ 2 + y ^ 2)) * X +
          C (2 * d * y ^ 2 - 4 * p * x * y)) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  dsimp [Fin.succAbove, Fin.lt_def]
  simp [Matrix.charmatrix, Matrix.scalar, Matrix.diagonal, bisymmetric5, map_pow, map_ofNat]
  ring

/-- Solve the two even-block coefficient equations by taking x/y as the
unknown. The cube sum controls the sign of the constant term of its quadratic. -/
private theorem exists_center_weights {d p S U : ℝ}
    (hp : 0 ≤ p) (hS : 0 < S) (hU : 0 < U) (hslack : 0 ≤ d * S - U) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      2 * (x ^ 2 + y ^ 2) = S ∧ 2 * d * y ^ 2 - 4 * p * x * y = U := by
  let v := Real.sqrt ((p * S) ^ 2 + U * (d * S - U))
  have hv2 : v ^ 2 = (p * S) ^ 2 + U * (d * S - U) :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg hU.le hslack))
  have hv : p * S ≤ v := by
    rw [← Real.sqrt_sq (mul_nonneg hp hS.le)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg hU.le hslack))
  let z := (v - p * S) / U
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hv) hU.le
  have hzdef : U * z + p * S = v := by
    dsimp [z]
    rw [mul_div_cancel₀ _ hU.ne']
    ring
  have hzquad : U * (1 + z ^ 2) + 2 * p * S * z = d * S := by
    apply mul_left_cancel₀ hU.ne'
    calc
      U * (U * (1 + z ^ 2) + 2 * p * S * z) =
          (U * z + p * S) ^ 2 - (p * S) ^ 2 + U ^ 2 := by ring
      _ = U * (d * S) := by rw [hzdef]; linear_combination hv2
  let y := Real.sqrt (S / (2 * (1 + z ^ 2)))
  have hden : 0 < 2 * (1 + z ^ 2) := by positivity
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : 2 * y ^ 2 * (1 + z ^ 2) = S := by
    rw [show y ^ 2 = S / (2 * (1 + z ^ 2)) from
      Real.sq_sqrt (div_nonneg hS.le hden.le)]
    field_simp
  refine ⟨z * y, y, mul_nonneg hz hy, hy, ?_, ?_⟩
  · linear_combination hy2
  · apply mul_left_cancel₀ hS.ne'
    linear_combination U * hy2 - 2 * y ^ 2 * hzquad

private theorem realizable_three_positive (r b c q k : ℝ) (hc : 0 < c)
    (hcb : c ≤ b) (hbr : b ≤ r) (hkr : k ≤ r) (hqk : q ≤ k)
    (ht : r + b + c = q + k) (hcube : 0 ≤ r ^ 3 + b ^ 3 + c ^ 3 - q ^ 3 - k ^ 3) :
    RealizableSpec5 ![r, b, c, -q, -k] := by
  let d := q - b
  let p := Real.sqrt (b * q)
  let S := k * (r + c) - r * c - b * q
  let U := r * c * k
  have hd : 0 < d := by dsimp [d]; linarith
  have hb : 0 < b := hc.trans_le hcb
  have hq : 0 < q := by dsimp [d] at hd; linarith
  have hk : 0 < k := hq.trans_le hqk
  have hU : 0 < U := mul_pos (mul_pos (hb.trans_le hbr) hc) hk
  have hcoeff : 3 * (d * S - U) = r ^ 3 + b ^ 3 + c ^ 3 - q ^ 3 - k ^ 3 := by
    dsimp [d, S, U]
    rw [show q = r + b + c - k by linarith]
    ring
  have hslack : 0 ≤ d * S - U := by linarith
  have hS : 0 < S := pos_of_mul_pos_right (by linarith : 0 < d * S) hd.le
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hp2 : p ^ 2 = b * q := Real.sq_sqrt (mul_nonneg hb.le hq.le)
  obtain ⟨x, y, hx, hy, hxy, hdet⟩ := exists_center_weights hp hS hU hslack
  refine ⟨bisymmetric5 d p x y, ⟨?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [bisymmetric5, hd.le, hp, hx, hy]
  · change (bisymmetric5 d p x y).charpoly = _
    have hsum : d = r + c - k := by dsimp [d]; linarith
    have hsecond : b * q + S = k * (r + c) - r * c := by dsimp [S]; ring
    have hOdd : (X + C d) * X - C (b * q) = (X - C b) * (X + C q) := by
      simp [d]
      ring
    have hEven : (X - C d) * X ^ 2 - C (b * q + S) * X + C U =
        (X - C r) * (X - C c) * (X + C k) := by
      simp [hsum, hsecond, U]
      ring
    rw [bisymmetric5_charpoly, hp2, hxy, hdet, hOdd, hEven]
    simp [spectrumPolynomial, Fin.prod_univ_succ]
    ring

/-- Spector's trace-zero criterion, including the weak moment bound and
all repeated or zero eigenvalues. -/
theorem spector_zero_trace_iff_proved (lam : Spec5)
    (horder : IsOrdered5 lam) (hperron : PerronCondition lam) (htrace : trace5 lam = 0) :
    RealizableSpec5 lam ↔ SpectorCondition lam := by
  constructor
  · rintro ⟨A, hA, hspec⟩
    refine ⟨htrace, hperron, ?_, ?_⟩
    · simpa only [hspec.trace_eq, htrace] using
        mcdonald_neumann_ineq_proved A lam hA hspec horder
    · rw [← trace_cube_eq hspec hA.1]
      exact trace_cube_nonneg hA.2
  · rintro ⟨_, _, h15, hcube⟩
    by_cases h2 : lam 2 ≤ 0
    · exact realizable_of_third_nonpos horder hperron htrace h15 h2
    · obtain ⟨h01, h12, _, h34⟩ := horder
      rw [trace5_eq] at htrace
      have h := realizable_three_positive (lam 0) (lam 1) (lam 2) (-lam 3) (-lam 4)
        (lt_of_not_ge h2) h12 h01 hperron.2 (neg_le_neg h34)
        (by linarith) (by simp [Fin.sum_univ_succ] at hcube; linarith)
      convert h using 1
      funext i
      fin_cases i <;> simp

end Sniep5
