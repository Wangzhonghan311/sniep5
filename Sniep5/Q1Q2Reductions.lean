module

public import Sniep5.BranchRSufficiency
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace Sniep5

open Matrix Polynomial

theorem q1_forces_reflection (a b c d q d1 d2 d3 d4 : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hq : 0 < q)
    (h2 : d2 = b*(a^2-c^2)/(c*d)) (h3 : d3 = d*(a^2-c^2)/(b*c))
    (h4 : d4-d1 = a^2*(b^2-d^2)/(b*c*d))
    (hflux : 0 = a^2*q*(b^2-d^2)/(b*c*d)) :
    b = d ∧ d1 = d4 ∧ d2 = d3 := by
  have hnum := (div_eq_zero_iff.mp hflux.symm).resolve_right (by positivity)
  have hsq : b^2 = d^2 := by
    have hn := (mul_eq_zero.mp hnum).resolve_left (by positivity)
    linarith
  have hbd := (sq_eq_sq₀ hb.le hd.le).mp hsq
  subst d
  refine ⟨rfl, ?_, ?_⟩
  · simpa [sub_eq_zero, eq_comm] using h4
  · rw [h2, h3, mul_comm c b]

theorem one_diag_forces_reflection (D a B l : ℝ)
    (hD : 0 < D) (ha : 0 < a) (hB : 0 < B) (hl : 0 < l)
    (h : -D*a*(B-D)/(B*l) = 0) : D = B := by
  have hnum := (div_eq_zero_iff.mp h).resolve_right (by positivity)
  have hsub := (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero (neg_ne_zero.mpr hD.ne') ha.ne')
  linarith

namespace Q2Adjacent

/-- The two plane rotations, in the manuscript vertex order (0,1,2,4,3). -/
def U (c s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![c, -s, 0, 0, 0; s, c, 0, 0, 0; 0, 0, c, -s, 0;
     0, 0, s, c, 0; 0, 0, 0, 0, 1]

/-- Reorder the rotated coordinates to the two odd and three even coordinates. -/
def oddEvenPermutation : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 1, 0; 1, 0, 0, 0, 0; 0, 0, 1, 0, 0;
     0, 1, 0, 0, 0; 0, 0, 0, 0, 1]

def Q_orth (c s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-s, 0, 0, c, 0; c, 0, 0, s, 0; 0, -s, c, 0, 0;
     0, c, s, 0, 0; 0, 0, 0, 0, 1]

theorem Q_orth_eq_rotation_mul_perm (c s : ℝ) :
    Q_orth c s = U c s * oddEvenPermutation := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q_orth, U, oddEvenPermutation, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Q_orth_orthogonal (c s : ℝ) (hu : c^2+s^2 = 1) :
    (Q_orth c s)ᵀ * Q_orth c s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q_orth, Matrix.mul_apply, Fin.sum_univ_succ] <;> grobner

/-- The original gamma-zero chart, with `b = w(c,s)` and
`C = (h-x)I + (2x-h)(c,s)(c,s)ᵀ`. -/
def gamma0Matrix (x h w c s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, x, 0, w*c;
     0, 0, 0, x, w*s;
     x, 0, h-x+(2*x-h)*c^2, (2*x-h)*c*s, 0;
     0, x, (2*x-h)*c*s, h-x+(2*x-h)*s^2, 0;
     w*c, w*s, 0, 0, h]

def gammaOdd (x h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, x; x, h-x]
def gammaEven (x h w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![x, x, 0; x, 0, w; 0, w, h]

noncomputable def gammaReflection (x h : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  reflect5 (h/2) 0 h x (Real.sqrt (x*(2*x-h)/2)) (x-h/2)

private theorem gamma0_blocks (x h w c s : ℝ) (hu : c^2+s^2 = 1) :
    ((Q_orth c s)ᵀ * gamma0Matrix x h w c s * Q_orth c s).submatrix
      finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (gammaOdd x h) 0 0 (gammaEven x h w) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Q_orth, gamma0Matrix, gammaOdd, gammaEven, Matrix.mul_apply, Fin.sum_univ_succ,
      finSumFinEquiv, Fin.castAdd, Fin.natAdd] <;> grobner

private theorem gamma0_block_charpoly (x h w : ℝ) (hw : w^2 = x*(2*x-h)) :
    (gammaOdd x h).charpoly * (gammaEven x h w).charpoly =
      (X-C (2*x))*(X^2+C (x-h)*X-C (x^2))^2 := by
  rw [gammaOdd, gammaEven, symmetric2_charpoly, tridiagonal3_charpoly, hw]
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_ofNat]
  ring

/-- Section 5.4, including the two characteristic polynomial factorizations. -/
theorem q2adj_gamma0_orth (x h w c s : ℝ) (hh : 0 < h) (hhx : h < x)
    (hw : w^2 = x*(2*x-h)) (hu : c^2+s^2 = 1) :
    Q_orth c s = U c s * oddEvenPermutation ∧
      (Q_orth c s)ᵀ * Q_orth c s = 1 ∧
      ((Q_orth c s)ᵀ * gamma0Matrix x h w c s * Q_orth c s).submatrix
        finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks (gammaOdd x h) 0 0 (gammaEven x h w) ∧
      (gamma0Matrix x h w c s).charpoly = (X-C (2*x))*(X^2+C (x-h)*X-C (x^2))^2 ∧
      (gammaReflection x h).charpoly = (X-C (2*x))*(X^2+C (x-h)*X-C (x^2))^2 := by
  have hQ := Q_orth_orthogonal c s hu
  have hblocks := gamma0_blocks x h w c s hu
  refine ⟨Q_orth_eq_rotation_mul_perm c s, hQ, hblocks, ?_, ?_⟩
  · have hcp := congrArg Matrix.charpoly hblocks
    rw [charpoly_submatrix_equiv, charpoly_orthogonal_conj _ _ hQ,
      Matrix.charpoly_fromBlocks_zero₁₂] at hcp
    exact hcp.trans (gamma0_block_charpoly x h w hw)
  · let v := Real.sqrt (x*(2*x-h)/2)
    have hv : (Real.sqrt 2 * v)^2 = x*(2*x-h) := by
      have hpos : 0 ≤ x*(2*x-h)/2 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), show v^2 = _ from Real.sq_sqrt hpos]
      ring
    change (reflect5 (h/2) 0 h x v (x-h/2)).charpoly = _
    rw [reflect5_charpoly_blocks, oddBlock, evenBlock,
      show h/2-(x-h/2) = h-x by ring, show h/2+(x-h/2) = x by ring]
    have ho : (!![h-x, x; x, 0] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
        (gammaOdd x h).charpoly := by
      rw [gammaOdd, symmetric2_charpoly, symmetric2_charpoly, mul_comm (X-C (h-x))]
    rw [ho]
    exact gamma0_block_charpoly x h _ hv

/-- The missing-edge chart, in the certificate-cycle vertex order. -/
noncomputable def missingEdgeMatrix (D T r s x : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, x, s, 0; 0, 0, 0, r, x; x, 0, D-T*r/s, 0, T;
     s, r, 0, D, 0; 0, x, T, 0, D-T*s/r]

private def missingEdgeOrder : Equiv.Perm (Fin 5) where
  toFun := ![0, 2, 4, 1, 3]
  invFun := ![0, 3, 1, 4, 2]
  left_inv := by decide
  right_inv := by decide

theorem q2adj_missing_edge_charpoly (D T r s x : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hx : x^2 = r^2+s^2) :
    (missingEdgeMatrix D T r s x).charpoly =
      (X-C D)*(X^2-C D*X-2*C (x^2))*(X^2-C (D-T*x^2/(r*s))*X-C (x^2)) := by
  have hreindex : (missingEdgeMatrix D T r s x).submatrix missingEdgeOrder missingEdgeOrder =
      cycle5 0 (D-T*r/s) (D-T*s/r) 0 D x T x r s := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← charpoly_submatrix_equiv _ missingEdgeOrder, hreindex, Matrix.charpoly]
  rw [show (cycle5 0 (D-T*r/s) (D-T*s/r) 0 D x T x r s).charmatrix =
      cycle5 X (X-C (D-T*r/s)) (X-C (D-T*s/r)) X (X-C D)
        (-C x) (-C T) (-C x) (-C r) (-C s) by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.charmatrix, Matrix.scalar, Matrix.diagonal, cycle5]]
  rw [det_cycle5]
  -- Clear denominators over the reals, keeping the polynomial indeterminate separate.
  apply Polynomial.funext
  intro t
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_neg, eval_ofNat]
  rw [hx]
  field_simp [hr.ne', hs.ne']
  grobner

end Q2Adjacent

export Q2Adjacent (q2adj_gamma0_orth q2adj_missing_edge_charpoly)

theorem twononadj_v0_charpoly (a h A : ℝ) (ha : 0 < a) (hh : 0 < h) (hA : 0 < A) :
    let E := A*a/h
    let B := A+E
    (cycle5 a 0 0 (a-h) 0 (Real.sqrt A) (Real.sqrt B) (Real.sqrt (a*h))
      (Real.sqrt B) (Real.sqrt E)).charpoly =
      (X-C a)*(X^2+C h*X-C B)*(X^2-C a*X-C (2*B)) := by
  intro E B
  have hE : 0 < E := by dsimp [E]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  rw [charpoly_cycle5 a (a-h) A B (a*h) B E hA.le hB.le (by positivity) hB.le hE.le]
  have hw : Real.sqrt A * Real.sqrt B * Real.sqrt (a*h) * Real.sqrt B * Real.sqrt E =
      A*a*B := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le,
      Real.sq_sqrt (mul_pos ha hh).le, Real.sq_sqrt hE.le]
    dsimp [E]
    field_simp [hh.ne']
  simp only [hw]
  apply Polynomial.funext
  intro t
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  dsimp [B, E]
  field_simp [hh.ne']
  ring

namespace Q2Nonadjacent

def matrix (p q r a b c d e : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, a, b, 0; 0, p, 0, c, d; a, 0, 0, 0, e;
     b, c, 0, q, 0; 0, d, e, 0, r]

def certificate (Q0 Q2 f g h0 i0 j0 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![Q0, f, 0, 0, j0; f, 0, g, 0, 0; 0, g, Q2, h0, 0;
     0, 0, h0, 0, i0; j0, 0, 0, i0, 0]

def direction (κ ell ν : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, κ, 0, 0, ell; -κ, 0, 0, ν, 1; 0, 0, 0, 0, 0;
     0, -ν, 0, 0, 0; -ell, -1, 0, 0, 0]

def commutator (M K : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ := M*K-K*M

/-- Multiplication of the matrices in §5.3 gives the trace from the eight positive positions. -/
private theorem trace_formula (p q r a b c d e Q0 Q2 f g h0 i0 j0 κ ell ν : ℝ)
    (h12 : a*κ=e) (h40 : d*κ+r*ell=0) (h34 : b*ell+c+d*ν=0)
    (h01 : p*κ+b*ν+d*ell=0) :
    (commutator (matrix p q r a b c d e) (direction κ ell ν) *
      commutator (certificate Q0 Q2 f g h0 i0 j0) (direction κ ell ν)).trace =
      (-2*(c*ν+d))*(2*f*κ) + (2*d)*(2*j0*ell) +
      2*((-e*ell)*(-g*κ) + (-c*κ)*(f*ν-i0*ell) +
        ((p-q)*ν+b*κ)*(-i0) + (p-r)*(f*ell+j0*κ-i0*ν) + (a*ell)*g) := by
  let H := !![0, 0, -e*ell, -c*κ, 0;
    0, -2*(c*ν+d), 0, (p-q)*ν+b*κ, p-r;
    -e*ell, 0, 0, 0, a*ell;
    -c*κ, (p-q)*ν+b*κ, 0, 2*c*ν, 0;
    0, p-r, a*ell, 0, 2*d]
  have hH : commutator (matrix p q r a b c d e) (direction κ ell ν) = H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [commutator, matrix, direction, H] <;>
      nlinarith only [h12, h40, h34, h01]
  rw [hH]
  simp [H, commutator, certificate, direction, Matrix.trace, Fin.sum_univ_succ]
  ring

end Q2Nonadjacent

open Q2Nonadjacent in
/-- The non-reflection chart satisfies the four projected tangent equations and the trace estimate. -/
theorem q2nonadj_chart_identities (x u n : ℝ) (hx : 0 < x) (hu : 0 < u) (hn : 0 < n) (hn1 : n < 1) :
    let p := x+u
    let Xc := x+1
    let A := p+1
    let B := p+Xc
    let Δ := A*B+Xc
    let db := B*u/Δ
    let da := x+db
    let D := B+db
    let m := (x+n*db)/da
    let q := n*db
    let r := x+q
    let f := Real.sqrt A
    let g := Real.sqrt B
    let h0 := 1/Real.sqrt n
    let i0 := Real.sqrt D
    let j0 := Real.sqrt (Xc/m)
    let W := f*g*h0*i0*j0
    let a := Real.sqrt (A*B)
    let b := Real.sqrt (m*Xc*D)
    let c := Real.sqrt (n*B)
    let d := Real.sqrt (m*Xc*A)
    let e := Real.sqrt (n*D)
    let κ := e/a
    let ell := -d*κ/r
    let ν := b*κ/r-c/d
    let K := direction κ ell ν
    let H := commutator (matrix p q r a b c d e) K
    let G := commutator (certificate (W*(1-n)/(D*Xc)) (W*(1-m)/D) f g h0 i0 j0) K
    a*κ=e ∧ d*κ+r*ell=0 ∧ b*ell+c+d*ν=0 ∧ p*κ+b*ν+d*ell=0 ∧
      q < p ∧ r < p ∧ b^2/d^2 < 2 ∧ G 1 4 < 0 ∧ (H*G).trace < 0 := by
  intro p Xc A B Δ db da D m q r f g h0 i0 j0 W a b c d e κ ell ν K H G
  have hX : 0 < Xc := by dsimp [Xc]; positivity
  have hA : 0 < A := by dsimp [A, p]; positivity
  have hB : 0 < B := by dsimp [B, p]; positivity
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  have hdb : 0 < db := by dsimp [db]; positivity
  have hda : 0 < da := by dsimp [da]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hr : 0 < r := by dsimp [r, q]; positivity
  have hf : 0 < f := Real.sqrt_pos.2 hA
  have hg : 0 < g := Real.sqrt_pos.2 hB
  have hh0 : 0 < h0 := by dsimp [h0]; positivity
  have hi : 0 < i0 := Real.sqrt_pos.2 hD
  have hj : 0 < j0 := by dsimp [j0]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hell : ell < 0 := by
    dsimp [ell]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) hκ) hr
  have hfsq : f^2 = A := Real.sq_sqrt hA.le
  have hgsq : g^2 = B := Real.sq_sqrt hB.le
  have hisq : i0^2 = D := Real.sq_sqrt hD.le
  have hjsq : j0^2 = Xc/m := Real.sq_sqrt (by positivity)
  have hhsq : h0^2 = 1/n := by
    dsimp [h0]
    rw [div_pow, one_pow, Real.sq_sqrt hn.le]
  have aeq : a = f*g := by
    apply (sq_eq_sq₀ ha.le (by positivity)).mp
    rw [mul_pow, hfsq, hgsq]
    exact Real.sq_sqrt (by positivity)
  have beq : b = m*j0*i0 := by
    apply (sq_eq_sq₀ hb.le (by positivity)).mp
    simp only [b, Real.sq_sqrt (show 0 ≤ m*Xc*D by positivity), mul_pow, hjsq, hisq]
    field_simp [hm.ne']
  have ceq : c = n*g*h0 := by
    apply (sq_eq_sq₀ hc.le (by positivity)).mp
    simp only [c, Real.sq_sqrt (show 0 ≤ n*B by positivity), mul_pow, hgsq, hhsq]
    field_simp [hn.ne']
  have deq : d = m*j0*f := by
    apply (sq_eq_sq₀ hd.le (by positivity)).mp
    simp only [d, Real.sq_sqrt (show 0 ≤ m*Xc*A by positivity), mul_pow, hjsq, hfsq]
    field_simp [hm.ne']
  have eeq : e = n*i0*h0 := by
    apply (sq_eq_sq₀ he.le (by positivity)).mp
    simp only [e, Real.sq_sqrt (show 0 ≤ n*D by positivity), mul_pow, hisq, hhsq]
    field_simp [hn.ne']
  have hdbu : db < u := by
    dsimp only [db]
    apply (div_lt_iff₀ hΔ).2
    rw [mul_comm u Δ]
    apply mul_lt_mul_of_pos_right _ hu
    have hA1 : 0 < A-1 := by dsimp [A, p]; linarith
    dsimp only [Δ]
    nlinarith only [mul_pos hA1 hB, hX]
  have hqu : q < u := (mul_lt_of_lt_one_left hdb hn1).trans hdbu
  have hpq : q < p := by dsimp [p]; linarith
  have hpr : r < p := by dsimp [r, p]; linarith
  have hDA : D-A = da := by dsimp [D, da, B, A, Xc]; ring
  have hmr : m*da = r := by dsimp only [m, r, q]; field_simp [hda.ne']
  have hb2 : b^2 = m*Xc*D := Real.sq_sqrt (by positivity)
  have hd2 : d^2 = m*Xc*A := Real.sq_sqrt (by positivity)
  have hratio : b^2/d^2 < 2 := by
    apply (div_lt_iff₀ (sq_pos_of_pos hd)).2
    rw [hb2, hd2]
    have hdA : D < 2*A := by dsimp [D, B, A, p, Xc]; linarith
    nlinarith only [mul_pos (mul_pos hm hX) (sub_pos.mpr hdA)]
  have hdi : d*i0 = b*f := by rw [deq, beq]; ring
  have hbi : b*i0 = d*f+r*j0 := by
    rw [show r = m*(D-A) by rw [hDA, hmr]]
    calc
      b*i0 = m*j0*i0^2 := by rw [beq]; ring
      _ = m*j0*D := by rw [hisq]
      _ = d*f+m*(D-A)*j0 := by rw [deq]; linear_combination -(m*j0)*hfsq
  have hbd : b^2-d^2 = Xc*r := by
    rw [hb2, hd2, ← hmr, ← hDA]
    ring
  have hbc : b*c/d = κ*B := by
    dsimp only [κ]
    rw [beq, ceq, deq, eeq, aeq, ← hgsq]
    field_simp [hm.ne', hj.ne', hf.ne', hg.ne']
  have hXDB : 0 < Xc*D-B*da := by
    have hid : Xc*D-B*da = 2*A*B*Xc/Δ := by
      dsimp [D, da, db, Δ, Xc, A, B, p]
      field_simp
      ring
    rw [hid]
    positivity
  have hnu : 0 < ν := by
    dsimp only [ν]
    apply sub_pos.mpr
    have heq : b*κ/r = (c/d)*(Xc*D/(B*da)) := by
      apply (mul_right_cancel₀ hd.ne')
      calc
        b*κ/r*d = (b*c/d)*(d^2)*κ/(r*c) := by
          field_simp [hd.ne', hr.ne', hc.ne']
        _ = c/d*(Xc*D/(B*da))*d := by
          -- Use the paired square-root generators to cancel the positive factors.
          dsimp only [κ]
          rw [beq, ceq, deq, eeq, aeq, ← hmr, ← hgsq]
          field_simp [hm.ne', hj.ne', hf.ne', hg.ne', hn.ne', hh0.ne', hda.ne', hi.ne']
          rw [hisq, hjsq]
          field_simp [hm.ne']
    rw [heq]
    have ht : 1 < Xc*D/(B*da) := (lt_div_iff₀ (mul_pos hB hda)).2 (by linarith)
    exact lt_mul_of_one_lt_right (by positivity) ht
  have h12 : a*κ=e := by dsimp [κ]; field_simp [ha.ne']
  have h40 : d*κ+r*ell=0 := by dsimp [ell]; field_simp [hr.ne']; ring
  have h34 : b*ell+c+d*ν=0 := by
    dsimp [ell, ν]
    field_simp [hr.ne', hd.ne']
    ring
  have h01 : p*κ+b*ν+d*ell=0 := by
    calc
      _ = p*κ+(b^2-d^2)*κ/r-b*c/d := by
        dsimp [ell, ν]
        field_simp [hr.ne', hd.ne']
        ring
      _ = 0 := by rw [hbd, hbc]; field_simp [hr.ne']; dsimp [B]; ring
  have hg14 : G 1 4 = f*ell+j0*κ-i0*ν := by
    simp [G, K, Q2Nonadjacent.commutator, certificate, direction]
    ring
  have hgform : f*ell+j0*κ-i0*ν = f*(b*c/d^2-2*d*κ/r) := by
    have hjform : j0 = (b*i0-d*f)/r := (eq_div_iff hr.ne').mpr (by linarith only [hbi])
    have hiform : i0 = b*f/d := (eq_div_iff hd.ne').mpr (by linarith only [hdi])
    dsimp only [ell, ν]
    rw [hjform, hiform]
    field_simp [hr.ne', hd.ne']
    ring
  have hgneg : f*ell+j0*κ-i0*ν < 0 := by
    rw [hgform]
    apply mul_neg_of_pos_of_neg hf
    have hlt : c/d < b*κ/r := sub_pos.mp hnu
    have hfirst := mul_lt_mul_of_pos_left hlt (div_pos hb hd)
    have hsecond := mul_lt_mul_of_pos_right hratio (show 0 < d*κ/r by positivity)
    have hmid : b/d*(b*κ/r) = b^2/d^2*(d*κ/r) := by
      field_simp [hd.ne']
    rw [hmid, show b/d*(c/d) = b*c/d^2 by ring] at hfirst
    apply sub_neg.mpr
    calc
      b*c/d^2 < 2*(d*κ/r) := hfirst.trans hsecond
      _ = 2*d*κ/r := by ring
  refine ⟨h12,h40,h34,h01,hpq, hpr, hratio, by simpa only [hg14] using hgneg, ?_⟩
  change (Q2Nonadjacent.commutator (matrix p q r a b c d e) (direction κ ell ν) *
    Q2Nonadjacent.commutator (certificate _ _ f g h0 i0 j0) (direction κ ell ν)).trace < 0
  rw [trace_formula _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h12 h40 h34 h01]
  have h1 : (-2*(c*ν+d))*(2*f*κ) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) (by positivity)
  have h2 : (2*d)*(2*j0*ell) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) hell)
  have h3 : (-e*ell)*(-g*κ) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (neg_neg_of_pos he) hell)
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hg) hκ)
  have h4 : (-c*κ)*(f*ν-i0*ell) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hκ) (sub_pos.mpr ((mul_neg_of_pos_of_neg hi hell).trans
      (mul_pos hf hnu)))
  have h5 : ((p-q)*ν+b*κ)*(-i0) < 0 :=
    mul_neg_of_pos_of_neg
      (add_pos (mul_pos (sub_pos.mpr hpq) hnu) (mul_pos hb hκ)) (neg_neg_of_pos hi)
  have h6 : (p-r)*(f*ell+j0*κ-i0*ν) < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hpr) hgneg
  have h7 : (a*ell)*g < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha hell) hg
  linarith only [h1, h2, h3, h4, h5, h6, h7]

open Q2Nonadjacent in
/-- The non-reflection parameters in §5.3 make the second-order trace strictly negative. -/
theorem q2nonadj_neg_trace (x u n : ℝ) (hx : 0 < x) (hu : 0 < u) (hn : 0 < n) (hn1 : n < 1) :
    let p := x+u
    let Xc := x+1
    let A := p+1
    let B := p+Xc
    let Δ := A*B+Xc
    let db := B*u/Δ
    let da := x+db
    let D := B+db
    let m := (x+n*db)/da
    let q := n*db
    let r := x+q
    let f := Real.sqrt A
    let g := Real.sqrt B
    let h0 := 1/Real.sqrt n
    let i0 := Real.sqrt D
    let j0 := Real.sqrt (Xc/m)
    let W := f*g*h0*i0*j0
    let a := Real.sqrt (A*B)
    let b := Real.sqrt (m*Xc*D)
    let c := Real.sqrt (n*B)
    let d := Real.sqrt (m*Xc*A)
    let e := Real.sqrt (n*D)
    let κ := e/a
    let ell := -d*κ/r
    let ν := b*κ/r-c/d
    let K := direction κ ell ν
    let H := commutator (matrix p q r a b c d e) K
    let G := commutator (certificate (W*(1-n)/(D*Xc)) (W*(1-m)/D) f g h0 i0 j0) K
    q < p ∧ r < p ∧ b^2/d^2 < 2 ∧ G 1 4 < 0 ∧ (H*G).trace < 0 :=
  (q2nonadj_chart_identities x u n hx hu hn hn1).2.2.2.2

end Sniep5
