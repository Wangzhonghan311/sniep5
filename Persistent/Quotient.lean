module
public import Persistent.Seventy
public import Mathlib.Algebra.Polynomial.RingDivision
@[expose] public section
namespace Persistent.Change
open Polynomial
noncomputable section
variable (U Q T : ℝ)
def slope := a (C U) X (C (invB U))
def zlin := b (C U) (C Q) (C T) X (C (invB U)) (C (1/3))
def zbase := c (C U) (C Q) (C T) X (C (invB U)) (C (1/3))
def dbase := d (C U) (C Q) (C T) X (C (invB U)) (C (1/3))
def en := e (C U) (C Q) (C T) X (C (invB U))
def hn := h (C T) X (C (invB U))
def pc := zbase U Q T*dbase U Q T
def f6 := Centered.red (slope U) (zlin U Q T) (zbase U Q T) (dbase U Q T) (en U Q T) (hn U T) X
def g4 := G (C U) (C Q) (C T) X (C (invB U)) (C (1/3))
def R67 := resultant (f6 U Q T) (g4 U Q T) 6 4
def divisor := (pc U Q T)^2*(3*X-1)*(slope U)^3
def R45 := R67 U Q T / divisor U Q T

theorem leading_factor : 4^4*res70 U Q T=4*slope U*(3*slope U^2-1)*R67 U Q T :=
  Centered.reduced_resultant .. 
theorem positive_inv (hu : 2 < U) : 0 < invB U := inv_pos.mpr (by linarith)

theorem slope_degree (hu : 2 < U) : (slope U).natDegree=1 := by
  have hi := positive_inv U hu
  unfold slope a
  compute_degree <;> first | decide | norm_num
  exact hi.ne'

theorem pc_degree (hu : 2 < U) : (pc U Q T).natDegree=9 := by
  have hi := positive_inv U hu
  have dd : (dbase U Q T).natDegree=3 := by
    unfold dbase d H s
    compute_degree <;> first | decide | norm_num
    exact hi.ne'
  have dz : (zbase U Q T).natDegree=6 := by
    unfold zbase c d H s
    compute_degree <;> first | decide | norm_num
    exact hi.ne'
  have nd : dbase U Q T ≠ 0 := by intro e; simp [e] at dd
  have nz : zbase U Q T ≠ 0 := by intro e; simp [e] at dz
  rw [pc,natDegree_mul nz nd,dz,dd]

theorem nonzero_slope (hu : 2 < U) : slope U ≠ 0 :=
  fun e => by have h := slope_degree U hu; simp [e] at h
theorem nonzero_pc (hu : 2 < U) : pc U Q T ≠ 0 :=
  fun e => by have h := pc_degree U Q T hu; simp [e] at h

theorem degree67 (hu : 2 < U) : (R67 U Q T).natDegree=67 := by
  have hi := positive_inv U hu
  have de : (4*slope U*(3*slope U^2-1)).natDegree=3 := by
    unfold slope a
    compute_degree <;> first | decide | norm_num
    exact hi.ne'
  have ne : res70 U Q T ≠ 0 := fun e => by have h := degree70 U Q T hu; simp [e] at h
  have h := leading_factor U Q T
  have hn : (4:ℝ[X])^4 ≠ 0 := by norm_num
  have n := mul_ne_zero hn ne
  rw [h] at n
  have eq := congrArg natDegree h
  rw [natDegree_mul hn ne,natDegree_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n),
    de,degree70 U Q T hu,natDegree_pow,natDegree_ofNat] at eq
  omega

theorem divisor_degree (hu : 2 < U) : (divisor U Q T).natDegree=22 := by
  have ht : (3*X-1 : ℝ[X]).natDegree=1 := by compute_degree; norm_num
  have nt : (3*X-1 : ℝ[X]) ≠ 0 := by intro h; simp [h] at ht
  have np := pow_ne_zero 2 (nonzero_pc U Q T hu)
  have na := pow_ne_zero 3 (nonzero_slope U hu)
  rw [divisor,natDegree_mul (mul_ne_zero np nt) na,natDegree_mul np nt,
    natDegree_pow,natDegree_pow,pc_degree U Q T hu,slope_degree U hu,ht]

theorem exact_quotient (hu : 2 < U) : R67 U Q T=divisor U Q T*R45 U Q T := by
  have hd : divisor U Q T ∣ R67 U Q T :=
    Centered.universal_factors (Centered.low ..) (Centered.high ..)
      (nonzero_pc U Q T hu) (nonzero_slope U hu)
  have nd : divisor U Q T ≠ 0 := fun e => by have h := divisor_degree U Q T hu; simp [e] at h
  exact (EuclideanDomain.mul_div_cancel' nd hd).symm

theorem degree45 (hu : 2 < U) : (R45 U Q T).natDegree=45 := by
  have h := degree67 U Q T hu
  have ne : R67 U Q T ≠ 0 := fun e => by simp [e] at h
  rw [exact_quotient U Q T hu] at h ne
  rw [natDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),divisor_degree U Q T hu] at h
  omega
end
end Persistent.Change
