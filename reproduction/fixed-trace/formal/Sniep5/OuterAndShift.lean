module

public import Sniep5.BranchCSufficiency

@[expose] public section

namespace Sniep5

open Matrix Polynomial

/-- The five weights of Lemma 3.1 recover every coordinate in the normalized list. -/
theorem u1_barycentric (mu2 mu3 mu4 mu5 : ℝ)
    (_h12 : mu2 ≤ 1) (h23 : mu3 ≤ mu2) (_h34 : mu4 ≤ mu3) (h45 : mu5 ≤ mu4)
    (hs : 0 < 1 + mu2 + mu3 + mu4 + mu5)
    (h3 : 1 + mu2 + mu3 + mu4 + mu5 < mu3) (h5 : 0 ≤ 1 + mu5) :
    let s := 1 + mu2 + mu3 + mu4 + mu5
    let wc := s
    let wd := mu2 - mu3
    let we := mu4 - mu5
    let wi := 2 * (mu3 - s)
    let wl := 2 * (1 + mu5)
    0 < wc ∧ 0 < wi ∧ 0 ≤ wd ∧ 0 ≤ we ∧ 0 ≤ wl ∧
      wc + wd + we + wi + wl = 1 ∧
      (wc • ![1, 1, 1, -1, -1] + wd • ![1, 1, 0, -1, -1] +
        we • ![1, 0, 0, 0, -1] + wi • ![1, 1/2, 1/2, -1, -1] +
        wl • ![1, 0, 0, -1/2, -1/2] : Fin 5 → ℝ) = ![1, mu2, mu3, mu4, mu5] := by
  dsimp only
  refine ⟨hs, by linarith, sub_nonneg.mpr h23, sub_nonneg.mpr h45, by linarith,
    by ring, ?_⟩
  funext j
  fin_cases j <;> simp [Pi.add_apply, smul_eq_mul] <;> ring

/-- Strict low trace and the Perron bound determine the signs and separate the top root. -/
theorem strict_low_trace_signs (l1 l2 l3 l4 l5 tau : ℝ)
    (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (_h34 : l4 ≤ l3) (h45 : l5 ≤ l4)
    (hsum : tau = l1 + l2 + l3 + l4 + l5) (h15 : 0 ≤ l1 + l5)
    (h3 : tau < l3) (ht : 0 < tau) :
    l2 < l1 ∧ 0 < l3 ∧ l4 < 0 ∧ l5 < 0 := by
  have h4 : l4 < 0 := by linarith
  refine ⟨lt_of_le_of_ne h12 ?_, ht.trans h3, h4, h45.trans_lt h4⟩
  intro heq
  linarith

theorem symmetric2_charpoly (a b c : ℝ) :
    (!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      (X - C a) * (X - C b) - C (c ^ 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [Matrix.charmatrix, Matrix.scalar, Matrix.diagonal, map_pow]
  ring

/-- Fiedler's two-by-two coupling with prescribed eigenvalues. -/
theorem fiedler_block_charpoly (p q a b : ℝ) (_hqa : q ≤ a) (hap : a ≤ p)
    (_hqb : q ≤ b) (hbp : b ≤ p) (hsum : p + q = a + b) :
    let c := Real.sqrt ((p - a) * (p - b))
    0 ≤ (p - a) * (p - b) ∧
      (!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm ∧
      (!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ).charpoly = (X - C p) * (X - C q) := by
  dsimp only
  have hc : 0 ≤ (p - a) * (p - b) := mul_nonneg (sub_nonneg.mpr hap) (sub_nonneg.mpr hbp)
  refine ⟨hc, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [symmetric2_charpoly, Real.sq_sqrt hc,
      show q = a + b - p by linarith]
    simp only [map_add, map_sub, map_mul]
    ring

end Sniep5
