module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

namespace Sniep5.Projection

open Polynomial Matrix
open scoped BigOperators

section Universal

variable {R : Type*} [CommRing R]

def D0 (j t : R) : R := 6 * j + t
def G0 (j t : R) : R := 4 * D0 j t
def v0 (half j t : R) : R := j + t * half
def Zn (half j t e2 e3 : R) : R := 4 * t * j * v0 half j t - 2 * t^3 + 8*t*e2 - 12*e3
def pn (half j t e2 e3 : R) : R := t^2 * D0 j t - Zn half j t e2 e3
def Nn (half j t e2 e3 : R) : R := 4*j^2 * D0 j t - Zn half j t e2 e3
def Bn (half third j t e2 e3 : R) : R :=
  (pn half j t e2 e3 - G0 j t * e2 - 2 * G0 j t * j * v0 half j t) * third
def Xn (half third j t e2 e3 e4 : R) : R :=
  let B := Bn half third j t e2 e3
  let G := G0 j t
  let v := v0 half j t
  (B + G*j*v)^2 - Zn half j t e2 e3 * G * v^2 - pn half j t e2 e3 * B + B^2 - e4*G^2
def dn (half third j t e2 e3 e4 : R) : R :=
  let B := Bn half third j t e2 e3
  let N := Nn half j t e2 e3
  (B + N) * (B*N + Xn half third j t e2 e3 e4)
def Jn (half third j t e2 e3 e4 : R) : R :=
  dn half third j t e2 e3 e4 + 2 * Bn half third j t e2 e3 *
    (Xn half third j t e2 e3 e4 - Nn half j t e2 e3 ^ 2)

/-- The constants `half` and `third` can be interpreted in any coefficient ring.
The trace identities below hold even before imposing their inverse relations. -/
def Hn (half third j t e2 e3 e4 e5 : R) : R :=
  let G := G0 j t
  let Z := Zn half j t e2 e3
  let N := Nn half j t e2 e3
  let B := Bn half third j t e2 e3
  t*N*(e5*G^2 - B*t*(B+N))*G - 4*B*Z*(Xn half third j t e2 e3 e4 - N^2) -
    dn half third j t e2 e3 e4 * (t*j*G + 2*Z)

def Kn (half third j t e2 e3 e4 : R) : R :=
  pn half j t e2 e3 * Jn half third j t e2 e3 e4 ^ 2 -
    2 * Bn half third j t e2 e3 * Xn half third j t e2 e3 e4 * t^2 *
      dn half third j t e2 e3 e4 * G0 j t

theorem Hn_trace_factor (half third j t e2 e3 e4 e5 : R) :
    let Z := Zn half j t e2 e3
    let N := Nn half j t e2 e3
    let B := Bn half third j t e2 e3
    let G := G0 j t
    Hn half third j t e2 e3 e4 e5 + 2*Z*Jn half third j t e2 e3 e4 =
      t*G*(N*(e5*G^2-B*t*(B+N)) - j*dn half third j t e2 e3 e4) := by
  dsimp [Hn, Jn]
  ring

theorem Kn_trace_factor (half third j t e2 e3 e4 : R) :
    Kn half third j t e2 e3 e4 + Zn half j t e2 e3 * Jn half third j t e2 e3 e4 ^ 2 =
      t^2 * (D0 j t * Jn half third j t e2 e3 e4 ^ 2 -
        2*Bn half third j t e2 e3*Xn half third j t e2 e3 e4*
          dn half third j t e2 e3 e4*G0 j t) := by
  unfold Kn pn
  ring

end Universal

section Shift

variable {F : Type*} [Field F]

def delta (t e2 e3 : F) : F := -20*t^3/9 + 8*t*e2 - 12*e3

/-- Expansion after replacing the spectral variable by `X + C u`. -/
theorem shift_coefficients (tau e2 e3 e4 e5 u : F) :
    (X^5 - C tau*X^4 + C e2*X^3 - C e3*X^2 + C e4*X - C e5).comp (X + C u) =
      X^5 - C (tau-5*u)*X^4 + C (e2-4*tau*u+10*u^2)*X^3 -
      C (e3-3*e2*u+6*tau*u^2-10*u^3)*X^2 +
      C (e4-2*e3*u+3*e2*u^2-4*tau*u^3+5*u^4)*X -
      C (e5-e4*u+e3*u^2-e2*u^3+tau*u^4-u^5) := by
  simp only [sub_comp, add_comp, X_pow_comp, C_mul_comp, X_comp, C_comp,
    map_sub, map_add, map_mul, map_pow, map_ofNat]
  ring

theorem delta_shift_expansion [CharZero F] (tau e2 e3 u : F) :
    delta (tau - 5*u) (e2 - 4*tau*u + 10*u^2) (e3 - 3*e2*u + 6*tau*u^2 - 10*u^3) =
      delta tau e2 e3 + 4*(tau^2/3-e2)*u + 4*tau*u^2/3 - 20*u^3/9 := by
  unfold delta
  ring

end Shift

def hnCoeffs : Fin 12 → ZMod 7 := ![0,5,0,2,6,2,3,2,2,1,2,4]
def knCoeffs : Fin 21 → ZMod 7 := ![3,3,4,5,0,6,2,6,5,3,2,3,2,2,2,0,3,0,0,4,6]

noncomputable def HnMod7 : (ZMod 7)[X] :=
  Hn (C ((2 : ZMod 7)⁻¹)) (C ((3 : ZMod 7)⁻¹)) X (C (-5)) (C 10) (C (-10)) (C 5) (C (-1))

noncomputable def KnMod7 : (ZMod 7)[X] :=
  Kn (C ((2 : ZMod 7)⁻¹)) (C ((3 : ZMod 7)⁻¹)) X (C (-5)) (C 10) (C (-10)) (C 5)

/-- Descending coefficients, with 20 shifts of (H_n) followed by 11 shifts of (K_n),
as in the reference determinant calculation. -/
def sylvesterMod7 : Matrix (Fin 31) (Fin 31) (ZMod 7) := fun i j =>
  if i.val < 20 then
    if h : i.val ≤ j.val ∧ j.val - i.val < 12 then hnCoeffs ⟨11 - (j.val - i.val), by omega⟩
    else 0
  else
    if h : i.val - 20 ≤ j.val ∧ j.val - (i.val - 20) < 21 then
      knCoeffs ⟨20 - (j.val - (i.val - 20)), by omega⟩
    else 0

private theorem halfMod7 : (2 : ZMod 7)⁻¹ = 4 :=
  ZMod.inv_eq_of_mul_eq_one 7 2 4 (by decide)

private theorem thirdMod7 : (3 : ZMod 7)⁻¹ = 5 :=
  ZMod.inv_eq_of_mul_eq_one 7 3 5 (by decide)

private theorem coeff_literal (a n : ℕ) [Nat.AtLeastTwo a] :
    (ofNat(a) : (ZMod 7)[X]).coeff n = if n = 0 then (ofNat(a) : ZMod 7) else 0 := by
  cases n <;> simp

theorem HnMod7_expansion :
    HnMod7 = ∑ i : Fin 12, C (hnCoeffs i) * X ^ i.val := by
  conv_rhs => simp [hnCoeffs, Fin.sum_univ_succ]
  simp only [HnMod7, Hn, pn, D0, G0, v0, Zn, Nn, Bn, Xn, dn,
    halfMod7, thirdMod7, map_ofNat, map_neg, map_one]
  ring_nf
  ext n
  by_cases h : n < 12
  · interval_cases n <;>
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_mul_ofNat,
        coeff_ofNat_zero, coeff_ofNat_succ] <;> decide
  · simp (disch := omega) only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_mul_ofNat,
      coeff_literal, ite_eq_right, zero_mul, add_zero, sub_zero]

theorem KnMod7_expansion :
    KnMod7 = ∑ i : Fin 21, C (knCoeffs i) * X ^ i.val := by
  conv_rhs => simp [knCoeffs, Fin.sum_univ_succ]
  simp only [KnMod7, Kn, pn, D0, G0, v0, Zn, Nn, Bn, Xn, dn, Jn,
    halfMod7, thirdMod7, map_ofNat, map_neg]
  ring_nf
  ext n
  by_cases h : n < 21
  · interval_cases n <;>
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_mul_ofNat,
        coeff_ofNat_zero, coeff_ofNat_succ] <;> decide
  · simp (disch := omega) only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_mul_ofNat,
      coeff_literal, ite_eq_right, zero_mul, add_zero, sub_zero]

/-! The row swap and triangular factors certify elimination over `ZMod 7`.
The product and both diagonals are checked in Lean. -/

private def pivotRows : Equiv.Perm (Fin 31) :=
  Equiv.swap 21 23

private def lowerEntries : Array (Array (ZMod 7)) :=
  #[
    #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    #[5,2,3,6,4,6,2,5,2,4,1,6,0,1,0,0,6,6,3,2,1,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,5,2,3,6,4,6,2,5,2,4,1,6,0,1,0,0,6,1,1,0,0,0,0,0,0,0,0,0],
    #[0,0,5,2,3,6,4,6,2,5,2,4,1,6,0,1,0,0,6,6,4,0,1,0,0,0,0,0,0,0,0],
    #[0,5,2,3,6,4,6,2,5,2,4,1,6,0,1,0,0,6,6,3,5,0,3,1,0,0,0,0,0,0,0],
    #[0,0,0,0,5,2,3,6,4,6,2,5,2,4,1,6,0,1,0,0,1,5,4,4,1,0,0,0,0,0,0],
    #[0,0,0,0,0,5,2,3,6,4,6,2,5,2,4,1,6,0,1,0,0,1,2,0,4,1,0,0,0,0,0],
    #[0,0,0,0,0,0,5,2,3,6,4,6,2,5,2,4,1,6,0,1,0,0,5,2,1,5,1,0,0,0,0],
    #[0,0,0,0,0,0,0,5,2,3,6,4,6,2,5,2,4,1,6,0,6,3,6,1,2,0,3,1,0,0,0],
    #[0,0,0,0,0,0,0,0,5,2,3,6,4,6,2,5,2,4,1,6,0,6,3,5,4,1,2,1,1,0,0],
    #[0,0,0,0,0,0,0,0,0,5,2,3,6,4,6,2,5,2,4,1,1,4,3,6,6,5,1,1,1,1,0],
    #[0,0,0,0,0,0,0,0,0,0,5,2,3,6,4,6,2,5,2,4,6,4,3,1,0,3,0,0,1,1,1]]

private def lower : Matrix (Fin 31) (Fin 31) (ZMod 7) :=
  fun i j => (lowerEntries[i.val]?.getD #[])[j.val]?.getD 0

private def upperEntries : Array (Array (ZMod 7)) :=
  #[
    #[4,2,1,2,2,3,2,6,2,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,4,2,1,2,2,3,2,6,2,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,4,2,1,2,2,3,2,6,2,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,4,2,1,2,2,3,2,6,2,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,4,2,1,2,2,3,2,6,2,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,4,2,1,2,2,3,2,6,2,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,4,2,1,2,2,3,2,6,2,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,4,2,1,2,2,3,2,6,2,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,4,2,1,2,2,3,2,6,2,0,5,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,4,2,1,2,2,3,2,6,2,0,5,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,4,2,1,2,2,3,2,6,2,0,5,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,4,2,1,2,2,3,2,6,2,0,5,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,4,2,1,2,2,3,2,6,2,0,5,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,1,2,2,3,2,6,2,0,5,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,1,2,2,3,2,6,2,0,5,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,1,2,2,3,2,6,2,0,5,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,1,2,2,3,2,6,2,0,5,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,1,2,2,3,2,6,2,0,5,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,1,2,2,3,2,6,2,0,5,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,1,2,2,3,2,6,2,0,5,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,2,4,3,1,1,1,6,4,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,4,4,3,1,0,1,1,1,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,6,0,6,4,5,2,3,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,2,0,4,5,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,3,4,0,1,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,4,1,4,3,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4,4,3,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,2,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,6,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3]]

private def upper : Matrix (Fin 31) (Fin 31) (ZMod 7) :=
  fun i j => (upperEntries[i.val]?.getD #[])[j.val]?.getD 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem factorization : lower * upper = sylvesterMod7.submatrix pivotRows id := by
  have check : ∀ i j : Fin 31, (lower * upper) i j = sylvesterMod7 (pivotRows i) j := by
    decide +kernel
  ext i j
  exact check i j

private theorem lower_triangular : lower.IsLowerTriangular := by
  have check : ∀ i j : Fin 31, (if i.val < j.val then lower i j else 0) = 0 := by decide
  intro i j hij
  simpa only [ite_eq_left (show i.val < j.val from hij)] using check i j

private theorem upper_triangular : upper.IsUpperTriangular := by
  have check : ∀ i j : Fin 31, (if j.val < i.val then upper i j else 0) = 0 := by decide
  intro i j hij
  simpa only [ite_eq_left (show j.val < i.val from hij)] using check i j

theorem sylvesterMod7_det : sylvesterMod7.det = (3 : ZMod 7) := by
  have hsign : Equiv.Perm.sign pivotRows = -1 :=
    Equiv.Perm.sign_swap (by decide : (21 : Fin 31) ≠ 23)
  have hdet := congrArg Matrix.det factorization
  rw [Matrix.det_mul, Matrix.det_permute, hsign,
    Matrix.det_of_isLowerTriangular lower lower_triangular,
    Matrix.det_of_isUpperTriangular upper_triangular] at hdet
  have hvalue : (∏ i : Fin 31, lower i i) * (∏ i : Fin 31, upper i i) = (4 : ZMod 7) := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    decide
  rw [hvalue] at hdet
  have hn : ((↑(-1 : ℤˣ) : ℤ) : ZMod 7) = -1 := by decide
  rw [hn, neg_one_mul] at hdet
  exact (neg_eq_iff_eq_neg.mp hdet.symm).trans (by decide)

theorem sylvesterMod7_det_ne_zero : sylvesterMod7.det ≠ 0 := by
  rw [sylvesterMod7_det]
  decide

end Sniep5.Projection
