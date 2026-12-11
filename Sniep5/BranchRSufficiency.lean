module

public import Sniep5.OuterAndShift

@[expose] public section

namespace Sniep5

open Matrix Polynomial

def reflect5 (g e h x y z0 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  cycle5 g e h e g x y y x z0

theorem reflect5_isSymm (g e h x y z0 : ℝ) : (reflect5 g e h x y z0).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem reflect5_nonneg (g e h x y z0 : ℝ)
    (hg : 0 ≤ g) (he : 0 ≤ e) (hh : 0 ≤ h)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z0) :
    ∀ i j, 0 ≤ reflect5 g e h x y z0 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [reflect5, cycle5, hg, he, hh, hx, hy, hz]

noncomputable def P_refl : Matrix (Fin 5) (Fin 5) ℝ :=
  let s := Real.sqrt 2 / 2
  !![s, 0, s, 0, 0;
     0, s, 0, s, 0;
     0, 0, 0, 0, 1;
     0, -s, 0, s, 0;
     -s, 0, s, 0, 0]

def oddBlock (g e x z0 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![g - z0, x; x, e]

noncomputable def evenBlock (g e h x y z0 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![g + z0, x, 0; x, e, Real.sqrt 2 * y; 0, Real.sqrt 2 * y, h]

theorem P_refl_orthogonal : P_reflᵀ * P_refl = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_refl, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The same ordered coordinates written on the sum type `Fin 2 ⊕ Fin 3`. -/
theorem reflect5_block_diagonal (g e h x y z0 : ℝ) :
    (P_reflᵀ * reflect5 g e h x y z0 * P_refl).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (oddBlock g e x z0) 0 0 (evenBlock g e h x y z0) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, P_refl, reflect5, cycle5, oddBlock, evenBlock,
      Matrix.mul_apply, Fin.sum_univ_succ, finSumFinEquiv, Fin.castAdd, Fin.natAdd] <;>
      ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> ring

theorem charpoly_orthogonal_conj {n : Type*} [Fintype n] [DecidableEq n]
    (P M : Matrix n n ℝ) (hP : Pᵀ * P = 1) :
    (Pᵀ * M * P).charpoly = M.charpoly := by
  have hP' : P * Pᵀ = 1 := mul_eq_one_comm.mp hP
  rw [mul_assoc, Matrix.charpoly_mul_comm, mul_assoc, hP', mul_one]

theorem charpoly_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix n n ℝ) (e : m ≃ n) :
    (M.submatrix e e).charpoly = M.charpoly :=
  Matrix.charpoly_reindex e.symm M

theorem reflect5_charpoly_blocks (g e h x y z0 : ℝ) :
    (reflect5 g e h x y z0).charpoly =
      (oddBlock g e x z0).charpoly * (evenBlock g e h x y z0).charpoly := by
  have hb := congrArg Matrix.charpoly (reflect5_block_diagonal g e h x y z0)
  rwa [charpoly_submatrix_equiv, charpoly_orthogonal_conj _ _ P_refl_orthogonal,
    Matrix.charpoly_fromBlocks_zero₁₂] at hb

theorem tridiagonal3_charpoly (a b c x y : ℝ) :
    (!![a, x, 0; x, b, y; 0, y, c] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
      X^3 - C (a + b + c) * X^2 + C (a*b + a*c + b*c - x^2 - y^2) * X -
        C (a*b*c - a*y^2 - c*x^2) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, Matrix.scalar, Matrix.diagonal, map_pow]
  ring

namespace BranchR

def Y (rho mu beta q k tau r : ℝ) : ℝ :=
  let d := q - mu
  k * (rho + beta) - rho * beta - mu * q + tau * d + 2 * (tau - d) * r - 4 * r^2

def Ar (mu q r : ℝ) : ℝ := 2 * (r + (q - mu))

def F (rho mu beta q k tau r e : ℝ) : ℝ :=
  let d := q - mu
  let y := Y rho mu beta q k tau r
  let A := Ar mu q r
  A*e^2 + (y + A*(tau - 4*r - d))*e +
    (-(2*r+d)*y - (tau-2*r)*mu*q + rho*beta*k)

def x2 (mu q e : ℝ) : ℝ := (mu - e) * (q + e)
noncomputable def y2 (rho mu beta q k tau r e : ℝ) : ℝ :=
  (Y rho mu beta q k tau r + Ar mu q r * e) / 2

private theorem even_second (rho mu beta q k tau r e : ℝ) :
    let w := 2*r-e+(q-mu)
    let h := tau-2*r
    w*e+w*h+e*h-x2 mu q e-2*y2 rho mu beta q k tau r e =
      rho*beta-k*(rho+beta) := by
  dsimp [x2, y2, Y, Ar]
  ring

private theorem even_det (rho mu beta q k tau r e : ℝ) :
    let w := 2*r-e+(q-mu)
    let h := tau-2*r
    F rho mu beta q k tau r e =
      w*e*h-w*(2*y2 rho mu beta q k tau r e)-h*x2 mu q e+rho*beta*k := by
  dsimp [F, x2, y2, Y, Ar]
  ring

end BranchR

open BranchR

/-- The left endpoint with zero even coupling has strictly positive residual. -/
theorem branchR_zero_coupling (rho mu beta q k tau r : ℝ)
    (hsum : tau = rho + mu + beta - q - k) (hkr : k ≤ rho)
    (hbeta : tau < beta) (hrb : beta < rho) (hk : 0 < k)
    (hr : 0 ≤ r) (hr2 : 2*r ≤ tau) :
    let h := tau - 2*r
    let v := -Y rho mu beta q k tau r / Ar mu q r
    F rho mu beta q k tau r v = (h-rho)*(h-beta)*(h+k) ∧
      0 < (h-rho)*(h-beta)*(h+k) := by
  dsimp only
  let v := -Y rho mu beta q k tau r / Ar mu q r
  let h := tau - 2*r
  let w := 2*r-v+(q-mu)
  change F rho mu beta q k tau r v = (h-rho)*(h-beta)*(h+k) ∧
    0 < (h-rho)*(h-beta)*(h+k)
  have ha : 0 < Ar mu q r := by unfold Ar; linarith
  have hy : y2 rho mu beta q k tau r v = 0 := by
    unfold y2 v
    field_simp [ha.ne']
    ring
  have hs := even_second rho mu beta q k tau r v
  change w*v+w*h+v*h-x2 mu q v-2*y2 rho mu beta q k tau r v = _ at hs
  have hd := even_det rho mu beta q k tau r v
  change F rho mu beta q k tau r v =
    w*v*h-w*(2*y2 rho mu beta q k tau r v)-h*x2 mu q v+rho*beta*k at hd
  rw [hy] at hs hd
  have ht : w + v + h = rho + beta - k := by dsimp [w, h]; linarith
  constructor
  · linear_combination hd + h * hs - h^2 * ht
  · have hhβ : h - beta < 0 := by dsimp [h]; linarith
    have hhρ : h - rho < 0 := by dsimp [h]; linarith
    exact mul_pos (mul_pos_of_neg_of_neg hhρ hhβ) (by dsimp [h]; linarith)

/-- The positive endpoint residual when the coupling constraint is active. -/
theorem branchR_left_endpoint (rho mu beta q k tau r : ℝ)
    (hsum : tau = rho + mu + beta - q - k) (hkr : k ≤ rho)
    (hbeta : tau < beta) (hrb : beta < rho) (hk : 0 < k)
    (hr : 0 ≤ r) (hr2 : 2*r ≤ tau) (_hY : Y rho mu beta q k tau r < 0) :
    let h := tau - 2*r
    let v := -Y rho mu beta q k tau r / Ar mu q r
    F rho mu beta q k tau r v = (h-rho)*(h-beta)*(h+k) ∧
      0 < (h-rho)*(h-beta)*(h+k) :=
  branchR_zero_coupling rho mu beta q k tau r hsum hkr hbeta hrb hk hr hr2

/-- The quadratic test realizes its prescribed assignment of odd and even eigenvalues. -/
theorem branchR_sufficiency (rho mu beta q k tau r e : ℝ)
    (hsum : tau = rho + mu + beta - q - k)
    (_hrm : mu < rho) (hrb : beta < rho) (hmu : tau < mu) (hbeta : tau < beta)
    (_ht : 0 < tau) (hq : 0 < q) (hk : 0 < k) (hkr : k ≤ rho) (_hqr : q ≤ rho)
    (hr : 0 ≤ r) (hr2 : 2*r ≤ tau) (he : 0 ≤ e) (her : e ≤ r)
    (hy : 0 < Y rho mu beta q k tau r + Ar mu q r * e)
    (hf : F rho mu beta q k tau r e = 0) :
    let d := q - mu
    let g := r-e
    let h := tau-2*r
    let z0 := r+d
    let M := reflect5 g e h (Real.sqrt (x2 mu q e)) (Real.sqrt (y2 rho mu beta q k tau r e)) z0
    0 < d ∧ 0 < x2 mu q e ∧ 0 < y2 rho mu beta q k tau r e ∧ 0 < z0 ∧
      (Y rho mu beta q k tau r < 0 →
        let v := -Y rho mu beta q k tau r / Ar mu q r
        F rho mu beta q k tau r v = (h-rho)*(h-beta)*(h+k) ∧
          0 < (h-rho)*(h-beta)*(h+k)) ∧
      M.IsSymm ∧ (∀ i j, 0 ≤ M i j) ∧
      M.charpoly = (X - C rho)*(X - C mu)*(X - C beta)*(X + C q)*(X + C k) := by
  dsimp only
  have hd : 0 < q - mu := by linarith
  have hx2 : 0 < x2 mu q e := by unfold x2; exact mul_pos (by linarith) (add_pos_of_pos_of_nonneg hq he)
  have hy2 : 0 < y2 rho mu beta q k tau r e := div_pos hy (by norm_num)
  have hz : 0 < r+(q-mu) := add_pos_of_nonneg_of_pos hr hd
  refine ⟨hd, hx2, hy2, hz, branchR_left_endpoint rho mu beta q k tau r hsum hkr hbeta hrb hk hr hr2,
    reflect5_isSymm .., reflect5_nonneg _ _ _ _ _ _ (sub_nonneg.mpr her) he
      (sub_nonneg.mpr hr2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hz.le, ?_⟩
  rw [reflect5_charpoly_blocks]
  have hodd : (oddBlock (r-e) e (Real.sqrt (x2 mu q e)) (r+(q-mu))).charpoly =
      (X-C mu)*(X+C q) := by
    rw [oddBlock, symmetric2_charpoly, Real.sq_sqrt hx2.le]
    simp only [x2, map_add, map_sub, map_mul]
    ring
  have heven : (evenBlock (r-e) e (tau-2*r) (Real.sqrt (x2 mu q e))
        (Real.sqrt (y2 rho mu beta q k tau r e)) (r+(q-mu))).charpoly =
      (X-C rho)*(X-C beta)*(X+C k) := by
    rw [evenBlock, tridiagonal3_charpoly, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sq_sqrt hx2.le, Real.sq_sqrt hy2.le]
    rw [show r-e+(r+(q-mu)) = 2*r-e+(q-mu) by ring]
    rw [show 2*r-e+(q-mu)+e+(tau-2*r) = rho+beta-k by linarith,
      even_second rho mu beta q k tau r e]
    have det := even_det rho mu beta q k tau r e
    rw [hf] at det
    rw [show (2*r-e+(q-mu))*e*(tau-2*r) -
          (2*r-e+(q-mu))*(2*y2 rho mu beta q k tau r e) - (tau-2*r)*x2 mu q e =
          -(rho*beta*k) by linarith]
    simp only [map_add, map_sub, map_mul, map_neg]
    ring
  rw [hodd, heven]
  ring

end Sniep5
