module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Sniep5

open Matrix

section HPattern

variable {F : Type*} [Field F]

/-- The factorization in Proposition 4.1, with the rational formulas explicitly assumed. -/
theorem H_factorization (x y T h a f J U : F) (hT : T ≠ 0)
    (hx : 1 - x^2 ≠ 0) (hy : 1 - y^2 ≠ 0)
    (ha : a = (T*y-h*x)/(1-x^2)) (hf : f = (x-h*T*y)/(T*(1-y^2)))
    (hJ : J*U = a^2*T*x*y-a*f*T^3+a*f*T-a*x-f^2*T^3*x*y+f*T^4*y) :
    let D := (1-x^2)*(1-y^2)
    let F1 := h*T*(1-x^2*y^2)-x*y*(T^2*(1-y^2)+1-x^2)
    let F3 := h*x*y*(T^2*(1-x^2)-(1-y^2))-T*(x^2-y^2)*(1-x^2-y^2)
    J*D^2*U + F1*F3 = 0 := by
  dsimp only
  rw [show J * ((1-x^2)*(1-y^2))^2 * U =
      J*U*((1-x^2)*(1-y^2))^2 by ring, hJ, ha, hf]
  field_simp
  ring

end HPattern

def H_zeroDiagonal {R : Type*} [Zero R] [One R] (a b c e f : R) : Matrix (Fin 5) (Fin 5) R :=
  !![0,0,a,b,c; 0,0,0,1,e; a,0,0,0,f; b,1,0,0,0; c,e,f,0,0]

theorem H_zero_diagonal_det {R : Type*} [CommRing R] (a b c e f : R) :
    (H_zeroDiagonal a b c e f).det = 2*a*f*(b*e-c) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, H_zeroDiagonal]
  dsimp [Fin.succAbove, Fin.lt_def]
  simp
  ring

theorem H_reflection_bound {R : Type*} [CommRing R] (p d h c : R) :
    let tau := 2*p+h
    (tau+c)*(tau+d-p)-(p+c-d)*(p+d-h) = (p+d)^2 + 4*p*h + h^2 + 2*h*c := by
  dsimp only
  ring

theorem H_reflection_bound_pos (p d h c : ℝ)
    (hp : 0 < p) (hd : 0 < d) (hh : 0 ≤ h) (hc : 0 < c) :
    let tau := 2*p+h
    0 < (tau+c)*(tau+d-p)-(p+c-d)*(p+d-h) := by
  dsimp only
  rw [H_reflection_bound]
  positivity

section Q0

noncomputable def q0Diag (a b c d e : ℝ) : ℝ := a+b+c-d+e+c*d*e/(a*b)
noncomputable def q0Edge (a b c d e : ℝ) : ℝ := -a-b-c-d*e/b

/-- The symmetric cyclic quadratic form from Lemma 5.1. -/
noncomputable def q0S (a b c d e : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let d0 := q0Diag a b c d e
  let d1 := q0Diag b c d e a
  let d2 := q0Diag c d e a b
  let d3 := q0Diag d e a b c
  let d4 := q0Diag e a b c d
  let w0 := q0Edge a b c d e
  let w1 := q0Edge b c d e a
  let w2 := q0Edge c d e a b
  let w3 := q0Edge d e a b c
  let w4 := q0Edge e a b c d
  !![d0, w0, b+c, e+a, w4;
     w0, d1, w1, c+d, a+b;
     b+c, w1, d2, w2, d+e;
     e+a, c+d, w2, d3, w3;
     w4, a+b, d+e, w3, d4]

noncomputable def q0Principal (a b c d e : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (q0S a b c d e).submatrix Fin.castSucc Fin.castSucc

set_option maxHeartbeats 2000000 in
theorem q0_principal_minor (a b c d e : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) :
    (q0Principal a b c d e).det = 4*(a+e)^2*(a*c+a*d+b*d+b*e+c*e) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Matrix.det_fin_three,
    Matrix.submatrix_apply, q0Principal, q0S]
  dsimp [Fin.succAbove, Fin.lt_def, q0Diag, q0Edge]
  simp
  field_simp [ha.ne', hb.ne', hc.ne', hd.ne', he.ne']
  ring

theorem q0_principal_minor_pos (a b c d e : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) : 0 < (q0Principal a b c d e).det := by
  rw [q0_principal_minor a b c d e ha hb hc hd he]
  positivity

/-- Restriction of the form to the two directions' first five coordinates.
The sixth coordinate (R) does not occur in the form. -/
noncomputable def q0Plane (S : Matrix (Fin 5) (Fin 5) ℝ) (u v : Fin 5 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![dotProduct u (S.mulVec u), dotProduct u (S.mulVec v);
     dotProduct v (S.mulVec u), dotProduct v (S.mulVec v)]

local macro "expand_q0_plane" : tactic => `(tactic|
  (rw [Matrix.det_fin_two]
   simp only [q0Plane, q0S, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
   dsimp [q0Diag, q0Edge]
   simp [q0Diag, q0Edge]))

set_option maxHeartbeats 2000000 in
theorem q0_exception_02_det (a e : ℝ) (he : 0 < e) (ha : e < a) :
    (q0Plane (q0S a a e (a^2/e) e) ![0,1,1,0,0] ![0,1,1,-1,-1]).det =
      -4*a^2*(2*a-e)/e := by
  have ha0 : 0 < a := he.trans ha
  expand_q0_plane
  field_simp [ha0.ne', he.ne']
  ring

set_option maxHeartbeats 2000000 in
theorem q0_exception_012_det (a b d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hda : a < d) (hdb : b < d) :
    (q0Plane (q0S a b a d b) ![(a+b-d)/(b-d),(a-d)/(b-d),0,0,1] ![-1,0,0,0,0]).det =
      -4*(d-a)*(d-b)*(d+a)*(d+b)/(b-d)^2 := by
  have hd := ha.trans hda
  have hbd : b-d ≠ 0 := (sub_neg.mpr hdb).ne
  expand_q0_plane
  field_simp [ha.ne', hb.ne', hd.ne', hbd]
  ring

set_option maxHeartbeats 2000000 in
theorem q0_exception_013_det (a b c : ℝ) (ha : 0 < a) (hac : a < c) (hcb : c < b) :
    (q0Plane (q0S a b c (a+b-c) b) ![0,1,1,1,0] ![1,0,0,0,1]).det = -(a-b)^2 := by
  have hc := ha.trans hac
  have hb := hc.trans hcb
  have hd : 0 < a+b-c := by linarith
  expand_q0_plane
  field_simp [ha.ne', hb.ne', hc.ne', hd.ne']
  ring

set_option maxHeartbeats 2000000 in
theorem q0_exception_0123_det (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    (q0Plane (q0S a b a b b) ![1,1,1,1,1] ![a/b-1,a/b-1,0,0,0]).det =
      -4*(a-b)^4/b^2 := by
  have hb := ha.trans hab
  expand_q0_plane
  field_simp [ha.ne', hb.ne']
  ring

theorem q0_exception_02_neg (a e : ℝ) (he : 0 < e) (ha : e < a) :
    (q0Plane (q0S a a e (a^2/e) e) ![0,1,1,0,0] ![0,1,1,-1,-1]).det < 0 := by
  rw [q0_exception_02_det a e he ha]
  have h : 0 < 2*a-e := by linarith
  have ha0 := he.trans ha
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
    (sq_pos_of_pos ha0)) h) he

theorem q0_exception_012_neg (a b d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hda : a < d) (hdb : b < d) :
    (q0Plane (q0S a b a d b) ![(a+b-d)/(b-d),(a-d)/(b-d),0,0,1] ![-1,0,0,0,0]).det < 0 := by
  rw [q0_exception_012_det a b d ha hb hda hdb]
  have hd := ha.trans hda
  have h1 : 0 < d-a := sub_pos.mpr hda
  have h2 : 0 < d-b := sub_pos.mpr hdb
  have h3 : (b-d) ≠ 0 := (sub_neg.mpr hdb).ne
  rw [show -4*(d-a)*(d-b)*(d+a)*(d+b)/(b-d)^2 =
    -(4*(d-a)*(d-b)*(d+a)*(d+b)/(b-d)^2) by ring]
  exact neg_neg_of_pos (by positivity)

theorem q0_exception_013_neg (a b c : ℝ) (ha : 0 < a) (hac : a < c) (hcb : c < b) :
    (q0Plane (q0S a b c (a+b-c) b) ![0,1,1,1,0] ![1,0,0,0,1]).det < 0 := by
  rw [q0_exception_013_det a b c ha hac hcb]
  exact neg_neg_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (hac.trans hcb).ne))

theorem q0_exception_0123_neg (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    (q0Plane (q0S a b a b b) ![1,1,1,1,1] ![a/b-1,a/b-1,0,0,0]).det < 0 := by
  rw [q0_exception_0123_det a b ha hab]
  have hb := ha.trans hab
  have hnz : (a-b) ≠ 0 := sub_ne_zero.mpr hab.ne
  rw [show -4*(a-b)^4/b^2 = -(4*(a-b)^4/b^2) by ring]
  exact neg_neg_of_pos (by positivity)

end Q0
end Sniep5
