module

public import Mathlib.Data.Set.Card
public import Sniep5.Spectrum
public import Sniep5.SylvesterValuation
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

namespace Sniep5

open Polynomial Projection Matrix

noncomputable section

variable {R : Type*} [CommRing R]

def t_u (t : R) : R[X] := C t - 5*X
def e2_u (t b : R) : R[X] := C b - 4*C t*X + 10*X^2
def e3_u (t b d : R) : R[X] := C d - 3*C b*X + 6*C t*X^2 - 10*X^3
def e4_u (t b d e : R) : R[X] := C e - 2*C d*X + 3*C b*X^2 - 4*C t*X^3 + 5*X^4
def e5_u (t b d e f : R) : R[X] := C f-C e*X+C d*X^2-C b*X^3+C t*X^4-X^5

def Hpoly (h k t b d e f : R) : R[X] := Hn (C h) (C k) X (C t) (C b) (C d) (C e) (C f)
def Kpoly (h k t b d e : R) : R[X] := Kn (C h) (C k) X (C t) (C b) (C d) (C e)

def t_lam (lam : Spec5) : ℝ[X] := t_u (trace5 lam)
def HnShift (lam : Spec5) : ℝ[X][X] :=
  let t := trace5 lam
  let b := spectrumCoeff lam 2
  let d := spectrumCoeff lam 3
  let e := spectrumCoeff lam 4
  let f := spectrumCoeff lam 5
  Hpoly (C (1/2)) (C (1/3)) (t_u t) (e2_u t b) (e3_u t b d) (e4_u t b d e) (e5_u t b d e f)

def KnShift (lam : Spec5) : ℝ[X][X] :=
  let t := trace5 lam
  let b := spectrumCoeff lam 2
  let d := spectrumCoeff lam 3
  let e := spectrumCoeff lam 4
  Kpoly (C (1/2)) (C (1/3)) (t_u t) (e2_u t b) (e3_u t b d) (e4_u t b d e)

def R_lam (lam : Spec5) : ℝ[X] := resultant (HnShift lam) (KnShift lam) 11 20

def delta_lam (lam : Spec5) : ℝ[X] :=
  let t := trace5 lam
  let b := spectrumCoeff lam 2
  C (delta t b (spectrumCoeff lam 3)) + C (4*(t^2/3-b))*X + C (4*t/3)*X^2 - C (20/9)*X^3

def S_lam (lam : Spec5) : ℝ[X] := R_lam lam / (t_lam lam ^ 20 * delta_lam lam ^ 29)

def AdmissiblePair (lam : Spec5) (u j : ℝ) : Prop :=
  0 ≤ u ∧ u < trace5 lam/5 ∧ 0 < j ∧
    BranchC.PolynomialTest (trace5 lam-5*u) (spectrumCoeff (shiftSpectrum lam u) 2)
      (spectrumCoeff (shiftSpectrum lam u) 3) (spectrumCoeff (shiftSpectrum lam u) 4)
      (spectrumCoeff (shiftSpectrum lam u) 5) j

theorem branchC_iff_exists_admissiblePair (lam : Spec5) :
    BranchCCondition lam ↔ ∃ u j, AdmissiblePair lam u j := by
  constructor
  · rintro ⟨u,j,hu,ht,h⟩
    exact ⟨u,j,hu,ht,h.2.2.1,h⟩
  · rintro ⟨u,j,hu,ht,_,h⟩
    exact ⟨u,j,hu,ht,h⟩

theorem AdmissiblePair.D0_pos {lam : Spec5} {u j : ℝ} (h : AdmissiblePair lam u j) :
    0 < D0 j (trace5 lam-5*u) := by
  unfold D0
  linarith [h.2.1,h.2.2.1]

theorem natDegree_t_lam (lam : Spec5) : (t_lam lam).natDegree = 1 := by
  unfold t_lam t_u
  compute_degree!

theorem natDegree_delta_lam (lam : Spec5) : (delta_lam lam).natDegree = 3 := by
  let a := delta (trace5 lam) (spectrumCoeff lam 2) (spectrumCoeff lam 3)
  let b := 4*((trace5 lam)^2/3-spectrumCoeff lam 2)
  let c := 4*trace5 lam/3
  change (C a + C b*X + C c*X^2-C (20/9 : ℝ)*X^3).natDegree = 3
  compute_degree <;> norm_num

section Degrees

variable (h k t b d e f : R)

set_option maxHeartbeats 4000000 in
theorem Hpoly_degree_le : (Hpoly h k t b d e f).natDegree ≤ 11 := by
  unfold Hpoly Hn dn Xn Bn Nn pn Zn v0 G0 D0
  dsimp only
  compute_degree

set_option maxHeartbeats 4000000 in
theorem Kpoly_degree_le : (Kpoly h k t b d e).natDegree ≤ 20 := by
  unfold Kpoly Kn Jn dn Xn Bn Nn pn Zn v0 G0 D0
  dsimp only
  compute_degree

set_option maxHeartbeats 5000000 in
theorem Hpoly_coeff_top (hk : 3*k=1) : (Hpoly h k t b d e f).coeff 11 = -49152*t := by
  simp only [Hpoly,Hn,dn,Xn,Bn,Nn,pn,Zn,v0,G0,D0]
  compute_degree <;> try decide
  linear_combination t * (393216 - 2359296*k^1 + 3538944*k^2) * hk

set_option maxHeartbeats 5000000 in
theorem Kpoly_coeff_top (hk : 3*k=1) : (Kpoly h k t b d e).coeff 20 = -235929600*t := by
  simp only [Kpoly,Kn,Jn,dn,Xn,Bn,Nn,pn,Zn,v0,G0,D0]
  compute_degree <;> try decide
  linear_combination t * (528482304 - 10645143552*k^1 + 72024588288*k^2 - 297611034624*k^3 + 684913065984*k^4 - 587068342272*k^5) * hk

end Degrees

theorem Hpoly_degree {t : ℝ} (b d e f : ℝ) (ht : t ≠ 0) :
    (Hpoly (1/2) (1/3) t b d e f).natDegree = 11 :=
  natDegree_eq_of_le_of_coeff_ne_zero (Hpoly_degree_le ..) (by
    rw [Hpoly_coeff_top _ _ _ _ _ _ _ (by norm_num)]; exact mul_ne_zero (by norm_num) ht)

theorem Kpoly_degree {t : ℝ} (b d e : ℝ) (ht : t ≠ 0) :
    (Kpoly (1/2) (1/3) t b d e).natDegree = 20 :=
  natDegree_eq_of_le_of_coeff_ne_zero (Kpoly_degree_le ..) (by
    rw [Kpoly_coeff_top _ _ _ _ _ _ (by norm_num)]; exact mul_ne_zero (by norm_num) ht)

theorem Hpoly_leadingCoeff {t : ℝ} (b d e f : ℝ) (ht : t ≠ 0) :
    (Hpoly (1/2) (1/3) t b d e f).leadingCoeff = -49152*t := by
  rw [leadingCoeff,Hpoly_degree _ _ _ _ ht,Hpoly_coeff_top _ _ _ _ _ _ _ (by norm_num)]

theorem Kpoly_leadingCoeff {t : ℝ} (b d e : ℝ) (ht : t ≠ 0) :
    (Kpoly (1/2) (1/3) t b d e).leadingCoeff = -235929600*t := by
  rw [leadingCoeff,Kpoly_degree _ _ _ ht,Kpoly_coeff_top _ _ _ _ _ _ (by norm_num)]

private theorem quintic_coefficients (lam : Spec5) (t b d e f : ℝ)
    (he : spectrumPolynomial lam = X^5-C t*X^4+C b*X^3-C d*X^2+C e*X-C f) :
    trace5 lam = t ∧ spectrumCoeff lam 2 = b ∧ spectrumCoeff lam 3 = d ∧
      spectrumCoeff lam 4 = e ∧ spectrumCoeff lam 5 = f := by
  have ht := spectrumPolynomial_coeff_four lam
  rw [he] at ht
  simp [coeff_C_mul,coeff_X_pow] at ht
  refine ⟨ht.symm, ?_⟩
  norm_num [spectrumCoeff,he,coeff_C_mul,coeff_X_pow]

private theorem shift_values (lam : Spec5) (u : ℝ) :
    let t := trace5 lam
    let b := spectrumCoeff lam 2
    let d := spectrumCoeff lam 3
    let e := spectrumCoeff lam 4
    let f := spectrumCoeff lam 5
    spectrumCoeff (shiftSpectrum lam u) 2 = (e2_u t b).eval u ∧
    spectrumCoeff (shiftSpectrum lam u) 3 = (e3_u t b d).eval u ∧
    spectrumCoeff (shiftSpectrum lam u) 4 = (e4_u t b d e).eval u ∧
    spectrumCoeff (shiftSpectrum lam u) 5 = (e5_u t b d e f).eval u := by
  have hc : spectrumPolynomial (shiftSpectrum lam u) = (spectrumPolynomial lam).comp (X+C u) := by
    simp only [spectrumPolynomial, prod_comp,sub_comp,X_comp,C_comp,shiftSpectrum,map_sub]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [spectrumPolynomial_expanded lam,shift_coefficients] at hc
  simpa [e2_u,e3_u,e4_u,e5_u] using (quintic_coefficients _ _ _ _ _ _ hc).2

/-- Exact regression witness from the supplemental solver, realized by the
symmetric cycle recovered from the polynomial test. -/
theorem delta_zero_can_be_admissible :
    ∃ lam : Spec5, (delta_lam lam).eval 0 = 0 ∧ AdmissiblePair lam 0 (529/600) ∧
      0 < D0 (529/600) (trace5 lam) := by
  let b : ℝ := -170617261/17280000
  let d : ℝ := -175417261/25920000
  let e : ℝ := 811803656319311023/41654476800000000
  let f : ℝ := 661331008442099161/39988297728000000
  have test : BranchC.PolynomialTest 1 b d e f (529/600) := by
    norm_num [BranchC.PolynomialTest,Hn,Kn,Jn,dn,Xn,Bn,Nn,pn,Zn,v0,G0,D0,b,d,e,f]
  obtain ⟨z,p,N,B,Y,c0,h⟩ := test.reconstruction (by norm_num)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,sym,_,_,poly⟩ := branchC_sufficiency _ 0 _ _ _ _ _ _ _ _ _ _ _ h
  have herm := Matrix.isHermitian_iff_isSymm.mpr sym
  let lam : Spec5 := herm.eigenvalues
  have eq : spectrumPolynomial lam = _ := herm.charpoly_eq.symm.trans poly
  obtain ⟨ht,hb,hd,he,hf⟩ := quintic_coefficients lam _ _ _ _ _ eq
  have hz : shiftSpectrum lam 0 = lam := by funext i; simp [shiftSpectrum]
  refine ⟨lam, ?_, ⟨le_rfl,by rw [ht]; norm_num,by norm_num,?_⟩, ?_⟩
  · norm_num [delta_lam,ht,hb,hd,delta,b,d]
  · simpa [ht,hz,hb,hd,he,hf] using test
  · rw [ht]; norm_num [D0]

private theorem Hpoly_map {T : Type*} [CommRing T] (φ : R →+* T) (h k t b d e f : R) :
    (Hpoly h k t b d e f).map φ = Hpoly (φ h) (φ k) (φ t) (φ b) (φ d) (φ e) (φ f) := by
  simp only [Hpoly,Hn,dn,Xn,Bn,Nn,pn,Zn,v0,G0,D0,Polynomial.map_add,Polynomial.map_sub,
    Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,map_X,map_C]

private theorem Kpoly_map {T : Type*} [CommRing T] (φ : R →+* T) (h k t b d e : R) :
    (Kpoly h k t b d e).map φ = Kpoly (φ h) (φ k) (φ t) (φ b) (φ d) (φ e) := by
  simp only [Kpoly,Kn,Jn,dn,Xn,Bn,Nn,pn,Zn,v0,G0,D0,Polynomial.map_add,Polynomial.map_sub,
    Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,map_X,map_C]

private theorem coeff_array {T : Type*} [CommRing T] {n : ℕ} (a : Fin n → T) (k : ℕ) :
    (∑ i, C (a i)*X^(i:ℕ)).coeff k = if h : k<n then a ⟨k,h⟩ else 0 := by
  classical
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k,h⟩ : Fin n)]
    · simp
    · intro i _ hi; exact ite_eq_right (fun he => hi (Fin.ext he.symm))
    · simp
  · apply Finset.sum_eq_zero
    intro i _; exact ite_eq_right (by have := i.isLt; omega)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem constant_resultant_mod7 : resultant HnMod7 KnMod7 11 20 ≠ 0 := by
  have he : sylvester HnMod7 KnMod7 11 20 =
      (sylvesterMod7.submatrix Fin.revPerm Fin.revPerm)ᵀ := by
    rw [HnMod7_expansion,KnMod7_expansion]
    ext i j
    simp only [sylvester,Matrix.of_apply,coeff_array,Matrix.transpose_apply,Matrix.submatrix_apply]
    revert i j
    decide +kernel
  rw [resultant,he,Matrix.det_transpose,Matrix.det_submatrix_equiv_self]
  exact sylvesterMod7_det_ne_zero

/-- The reduction is performed on ℤ[1/6], where both denominators are units. -/
theorem constant_resultant_ne_zero :
    resultant (Hpoly (1/2 : ℝ) (1/3) (-5) 10 (-10) 5 (-1))
      (Kpoly (1/2) (1/3) (-5) 10 (-10) 5) 11 20 ≠ 0 := by
  let L := Localization.Away (6 : ℤ)
  let v : L := IsLocalization.Away.invSelf (6 : ℤ)
  have hv : 6*v=1 := by simpa [v] using (IsLocalization.Away.mul_invSelf (S := L) (6 : ℤ))
  let H := Hpoly (3*v) (2*v) (-5) 10 (-10) 5 (-1)
  let K := Kpoly (3*v) (2*v) (-5) 10 (-10) 5
  let r : L →+* ℝ := IsLocalization.Away.lift 6 (g := Int.castRingHom ℝ) (by norm_num)
  let z : L →+* ZMod 7 := IsLocalization.Away.lift 6 (g := Int.castRingHom _) (by decide)
  have inj : Function.Injective r := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (6 : ℤ)) r).2
    intro x y
    constructor
    · exact congrArg r
    · intro eq
      have hxy : x=y := by simpa [r] using eq
      rw [hxy]
  have hr := congrArg r hv
  have hz := congrArg z hv
  simp only [map_mul,map_ofNat,map_one] at hr hz
  have vr : r v = 1/6 := by linarith
  have vz : z v = 6 := by
    calc z v = (6*6)*(z v) := by rw [show (6 : ZMod 7)*6 = 1 by decide,one_mul]
         _ = 6 := by rw [mul_assoc,hz,mul_one]
  have realmap : r (resultant H K 11 20) =
      resultant (Hpoly (1/2 : ℝ) (1/3) (-5) 10 (-10) 5 (-1))
        (Kpoly (1/2) (1/3) (-5) 10 (-10) 5) 11 20 := by
    rw [← resultant_map_map]; dsimp only [H,K]; rw [Hpoly_map,Kpoly_map]; congr 1 <;> norm_num [_root_.map_ofNat,vr]
  have modmap : z (resultant H K 11 20) = resultant HnMod7 KnMod7 11 20 := by
    rw [← resultant_map_map]; dsimp only [H,K]; rw [Hpoly_map,Kpoly_map]
    have h2 : 3 * (6 : ZMod 7) = 2⁻¹ := (ZMod.inv_eq_of_mul_eq_one 7 2 _ (by decide)).symm
    have h3 : 2 * (6 : ZMod 7) = 3⁻¹ := (ZMod.inv_eq_of_mul_eq_one 7 3 _ (by decide)).symm
    change _ = resultant (Hpoly (2⁻¹) (3⁻¹) (-5) 10 (-10) 5 (-1)) (Kpoly (2⁻¹) (3⁻¹) (-5) 10 (-10) 5) 11 20
    apply congrArg₂ (fun F G : (ZMod 7)[X] => resultant F G 11 20) <;> simp only [map_mul,_root_.map_ofNat,map_one,map_neg,vz,h2,h3]
  intro he
  have hzero := inj (realmap.trans (he.trans (map_zero r).symm))
  exact constant_resultant_mod7 (modmap.symm.trans (hzero ▸ map_zero z))

section Scaling

variable (s h k j t b d e f : R)

private theorem z_scale : Zn h (s*j) (s*t) (s^2*b) (s^3*d) = s^3*Zn h j t b d := by
  unfold Zn v0; ring

private theorem p_scale : pn h (s*j) (s*t) (s^2*b) (s^3*d) = s^3*pn h j t b d := by
  unfold pn; rw [z_scale]; unfold D0; ring

private theorem n_scale : Nn h (s*j) (s*t) (s^2*b) (s^3*d) = s^3*Nn h j t b d := by
  unfold Nn; rw [z_scale]; unfold D0; ring

private theorem b_scale : Bn h k (s*j) (s*t) (s^2*b) (s^3*d) = s^3*Bn h k j t b d := by
  unfold Bn; rw [p_scale]; unfold G0 D0 v0; ring

private theorem x_scale : Xn h k (s*j) (s*t) (s^2*b) (s^3*d) (s^4*e) = s^6*Xn h k j t b d e := by
  simp only [Xn,b_scale,z_scale,p_scale,G0,D0,v0]; ring

private theorem d_scale : dn h k (s*j) (s*t) (s^2*b) (s^3*d) (s^4*e) = s^9*dn h k j t b d e := by
  simp only [dn,b_scale,n_scale,x_scale]; ring

private theorem j_scale : Jn h k (s*j) (s*t) (s^2*b) (s^3*d) (s^4*e) = s^9*Jn h k j t b d e := by
  simp only [Jn,d_scale,b_scale,x_scale,n_scale]; ring

theorem Hn_weighted : Hn h k (s*j) (s*t) (s^2*b) (s^3*d) (s^4*e) (s^5*f) =
    s^12*Hn h k j t b d e f := by
  simp only [Hn,b_scale,n_scale,z_scale,x_scale,d_scale,G0,D0]; ring

theorem Kn_weighted : Kn h k (s*j) (s*t) (s^2*b) (s^3*d) (s^4*e) =
    s^21*Kn h k j t b d e := by
  simp only [Kn,b_scale,p_scale,x_scale,d_scale,j_scale,G0,D0]; ring

end Scaling

private theorem eval_Hpoly (h k t b d e f j : R) :
    (Hpoly h k t b d e f).eval j = Hn h k j t b d e f := by
  simp only [Hpoly,Hn,dn,Xn,Bn,Nn,pn,Zn,v0,G0,D0,eval_mul,eval_pow,eval_X,eval_C,
    eval_sub,eval_add,eval_ofNat]

private theorem eval_Kpoly (h k t b d e j : R) :
    (Kpoly h k t b d e).eval j = Kn h k j t b d e := by
  simp only [Kpoly,Kn,Jn,dn,Xn,Bn,Nn,pn,Zn,v0,G0,D0,eval_mul,eval_pow,eval_X,eval_C,
    eval_sub,eval_add,eval_ofNat]

private def res (t b d e f : ℝ) := resultant (Hpoly (1/2) (1/3) t b d e f)
  (Kpoly (1/2) (1/3) t b d e) 11 20

private theorem res_scale (s t b d e f : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    res (s*t) (s^2*b) (s^3*d) (s^4*e) (s^5*f) = s^251*res t b d e f := by
  let H := Hpoly (1/2) (1/3) t b d e f
  let K := Kpoly (1/2) (1/3) t b d e
  have dh : H.natDegree = 11 := Hpoly_degree _ _ _ _ ht
  have dk : K.natDegree = 20 := Kpoly_degree _ _ _ ht
  have hpoly : Hpoly (1/2) (1/3) (s*t) (s^2*b) (s^3*d) (s^4*e) (s^5*f) = C s * H.scaleRoots s := by
    apply Polynomial.funext
    intro y
    obtain ⟨j,rfl⟩ : ∃ j, y = s*j := ⟨y/s,by field_simp⟩
    rw [eval_mul,eval_C,scaleRoots_eval_mul,dh,eval_Hpoly,Hn_weighted]
    dsimp only [H]; rw [eval_Hpoly]; ring
  have kpoly : Kpoly (1/2) (1/3) (s*t) (s^2*b) (s^3*d) (s^4*e) = C s * K.scaleRoots s := by
    apply Polynomial.funext
    intro y
    obtain ⟨j,rfl⟩ : ∃ j, y = s*j := ⟨y/s,by field_simp⟩
    rw [eval_mul,eval_C,scaleRoots_eval_mul,dk,eval_Kpoly,Kn_weighted]
    dsimp only [K]; rw [eval_Kpoly]; ring
  have scale := resultant_scaleRoots H K s
  rw [natDegree_scaleRoots,natDegree_scaleRoots,dh,dk] at scale
  unfold res
  rw [hpoly,kpoly,resultant_C_mul_left,resultant_C_mul_right,scale]
  ring

private def project (T B D E F : ℝ[X]) : ℝ[X] :=
  resultant (Hpoly (C (1/2)) (C (1/3)) T B D E F) (Kpoly (C (1/2)) (C (1/3)) T B D E) 11 20

private theorem eval_project (T B D E F : ℝ[X]) (v : ℝ) :
    (project T B D E F).eval v = res (T.eval v) (B.eval v) (D.eval v) (E.eval v) (F.eval v) := by
  change (evalRingHom v) _ = _
  unfold project
  rw [← resultant_map_map,Hpoly_map,Kpoly_map]
  unfold res
  congr 1 <;> simp

private theorem reverse_eval (P : ℝ[X]) {x : ℝ} (hx : x ≠ 0) :
    P.reverse.eval x = x^P.natDegree * P.eval x⁻¹ := by
  let := invertibleOfNonzero (inv_ne_zero hx)
  have h := eval₂_reverse_mul_pow (RingHom.id ℝ) x⁻¹ P
  simp only [invOf_eq_inv,inv_inv,eval₂_id,inv_pow] at h
  field_simp at h
  simpa only [one_div] using h

private theorem eval_reflect_inv (P : ℝ[X]) (n : ℕ) (hp : P.natDegree ≤ n) {x : ℝ} (hx : x ≠ 0) :
    P.eval x = x^n*(reflect n P).eval x⁻¹ := by
  let := invertibleOfNonzero hx
  simpa only [invOf_eq_inv,eval₂_id,mul_comm] using (eval₂_reflect_mul_pow (RingHom.id ℝ) x n P hp).symm

theorem R_lam_top (lam : Spec5) :
    (R_lam lam).natDegree = 251 ∧ (R_lam lam).leadingCoeff =
      resultant (Hpoly (1/2 : ℝ) (1/3) (-5) 10 (-10) 5 (-1))
        (Kpoly (1/2) (1/3) (-5) 10 (-10) 5) 11 20 := by
  let t := trace5 lam
  let b := spectrumCoeff lam 2
  let d := spectrumCoeff lam 3
  let e := spectrumCoeff lam 4
  let f := spectrumCoeff lam 5
  let T := t_u t
  let B := e2_u t b
  let D := e3_u t b d
  let E := e4_u t b d e
  let F := e5_u t b d e f
  let P := project (reflect 1 T) (reflect 2 B) (reflect 3 D) (reflect 4 E) (reflect 5 F)
  have constTerm : P.eval 0 = res (-5) 10 (-10) 5 (-1) := by
    rw [show P = _ from rfl, eval_project]
    congr 1 <;> simp only [← coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero,T,B,D,E,F,t_u,e2_u,e3_u,e4_u,e5_u]
      <;> compute_degree <;> norm_num
  have c0 : P.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero,constTerm]; exact constant_resultant_ne_zero
  have np : P ≠ 0 := fun h => c0 (by rw [h,coeff_zero])
  have nr : P.reverse ≠ 0 := mt reverse_eq_zero.mp np
  have eq : R_lam lam * X^P.natDegree = P.reverse * X^251 := by
    apply eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (|t|+1)).mono ?_
    intro x hx
    change |t|+1 < x at hx
    have hxpos : 0 < x := by linarith [abs_nonneg t]
    have ht : T.eval x ≠ 0 := by simp only [T,t_u,eval_sub,eval_C,eval_mul,eval_ofNat,eval_X]; linarith [le_abs_self t]
    have eqT := eval_reflect_inv T 1 (by dsimp only [T,t_u]; compute_degree) hxpos.ne'
    have eqB := eval_reflect_inv B 2 (by dsimp only [B,e2_u]; compute_degree) hxpos.ne'
    have eqD := eval_reflect_inv D 3 (by dsimp only [D,e3_u]; compute_degree) hxpos.ne'
    have eqE := eval_reflect_inv E 4 (by dsimp only [E,e4_u]; compute_degree) hxpos.ne'
    have eqF := eval_reflect_inv F 5 (by dsimp only [F,e5_u]; compute_degree) hxpos.ne'
    rw [pow_one] at eqT
    change eval x (_*_) = eval x (_*_)
    simp only [eval_mul,eval_pow,eval_X,reverse_eval P hxpos.ne']
    change eval x (project T B D E F) * _ = _ * eval x⁻¹ P * _
    rw [eval_project,eqT,eqB,eqD,eqE,eqF,res_scale _ _ _ _ _ _ hxpos.ne'
      (fun h => ht (eqT.trans (by rw [h,mul_zero])))]
    dsimp only [P]; rw [eval_project]; ring
  have nR : R_lam lam ≠ 0 := fun h => mul_ne_zero nr (pow_ne_zero _ X_ne_zero)
    (eq.symm.trans (by rw [h,zero_mul]))
  have hd := congrArg natDegree eq
  rw [natDegree_mul_X_pow _ nR,natDegree_mul_X_pow _ nr,reverse_natDegree,
    natTrailingDegree_eq_zero.mpr (Or.inr c0),Nat.sub_zero] at hd
  refine ⟨by omega, ?_⟩
  have lc := congrArg leadingCoeff eq
  rw [leadingCoeff_mul_X_pow,leadingCoeff_mul_X_pow,reverse_leadingCoeff,
    trailingCoeff_eq_coeff_zero c0,coeff_zero_eq_eval_zero,constTerm] at lc
  exact lc

theorem R_lam_ne_zero (lam : Spec5) : R_lam lam ≠ 0 := by
  intro h
  simpa [h] using (R_lam_top lam).1

section FirstSubresultant

/-- A monomial of bidegree (i,j) is absent whenever i+j exceeds n. -/
private def TotalLE (n : ℕ) (P : ℝ[X][X]) : Prop :=
  ∀ i j, n < i+j → (P.coeff i).coeff j = 0

namespace TotalLE
variable {n m : ℕ} {P Q : ℝ[X][X]}

private theorem add (p : TotalLE n P) (q : TotalLE n Q) : TotalLE n (P+Q) :=
  fun i j h => by simp only [coeff_add,p i j h,q i j h,add_zero]

private theorem sub (p : TotalLE n P) (q : TotalLE n Q) : TotalLE n (P-Q) :=
  fun i j h => by simp only [coeff_sub,p i j h,q i j h,sub_zero]

private theorem mul (p : TotalLE m P) (q : TotalLE n Q) : TotalLE (m+n) (P*Q) := by
  intro i j h
  rw [coeff_mul,finsetSum_coeff]
  apply Finset.sum_eq_zero
  rintro ⟨i₁,i₂⟩ hi
  have ei := Finset.mem_antidiagonal.mp hi
  change i₁+i₂=i at ei
  rw [coeff_mul]; apply Finset.sum_eq_zero
  rintro ⟨j₁,j₂⟩ hj
  have ej := Finset.mem_antidiagonal.mp hj
  change j₁+j₂=j at ej
  by_cases hh : m < i₁+j₁
  · simp [p i₁ j₁ hh]
  · simp [q i₂ j₂ (by omega)]

private theorem const {f : ℝ[X]} (h : f.natDegree ≤ n) : TotalLE n (C f) := by
  rintro (_|i) j hh
  · simpa using (coeff_eq_zero_of_natDegree_lt (show f.natDegree < j by omega))
  · simp

private theorem var : TotalLE 1 X := by
  intro i j hh
  rw [coeff_X]; split_ifs with h
  · subst i; exact coeff_eq_zero_of_natDegree_lt (by simp; omega)
  · simp

private theorem literal (n : ℕ) : TotalLE 0 (n : ℝ[X][X]) := by
  simpa using (const (f := (n:ℝ[X])) (by simp) : TotalLE 0 (C (n:ℝ[X])))

private theorem pow (p : TotalLE n P) (r : ℕ) : TotalLE (n*r) (P^r) := by
  induction r with
  | zero => simpa using literal 1
  | succ r ih => simpa only [pow_succ,Nat.mul_succ] using ih.mul p

private theorem coeff_bound (p : TotalLE n P) {i : ℕ} (h : P.coeff i ≠ 0) :
    (P.coeff i).natDegree + i ≤ n := by
  by_contra! hh
  exact leadingCoeff_ne_zero.mpr h (p i _ (by omega))

end TotalLE

private theorem HK_total {h k t b d e f : ℝ[X][X]}
    (hh : TotalLE 0 h) (hk : TotalLE 0 k) (ht : TotalLE 1 t) (hb : TotalLE 2 b)
    (hd : TotalLE 3 d) (he : TotalLE 4 e) (hf : TotalLE 5 f) :
    TotalLE 12 (Hn h k X t b d e f) ∧ TotalLE 21 (Kn h k X t b d e) := by
  have lit := TotalLE.literal
  have j := TotalLE.var
  have D := ((lit 6).mul j).add ht
  have G := (lit 4).mul D
  have v := j.add (ht.mul hh)
  have Z := ((((((lit 4).mul ht).mul j).mul v).sub ((lit 2).mul (ht.pow 3))).add (((lit 8).mul ht).mul hb)).sub ((lit 12).mul hd)
  have p := ((ht.pow 2).mul D).sub Z
  have N := (((lit 4).mul (j.pow 2)).mul D).sub Z
  have B := (((p.sub (G.mul hb)).sub ((((lit 2).mul G).mul j).mul v)).mul hk)
  have V := (((((B.add ((G.mul j).mul v)).pow 2).sub ((Z.mul G).mul (v.pow 2))).sub (p.mul B)).add (B.pow 2)).sub (he.mul (G.pow 2))
  have d' := (B.add N).mul ((B.mul N).add V)
  have J := d'.add (((lit 2).mul B).mul (V.sub (N.pow 2)))
  have firstTerm := ((ht.mul N).mul ((hf.mul (G.pow 2)).sub ((B.mul ht).mul (B.add N)))).mul G
  exact ⟨(firstTerm.sub ((((lit 4).mul B).mul Z).mul (V.sub (N.pow 2)))).sub
    (d'.mul (((ht.mul j).mul G).add ((lit 2).mul Z))),
    (p.mul (J.pow 2)).sub ((((((lit 2).mul B).mul V).mul (ht.pow 2)).mul d').mul G)⟩

/-- Column index for the first subresultant, in descending degree order. -/
def minorColumn (i : Fin 2) (j : Fin 29) := if j.val < 28 then 29-j.val else i.val
private def minorWeight (r : Fin 29) := if r.val < 10 then 21+r.val else 12+(r.val-10)

/-- The 29-by-29 minor on columns 29,28,…,2,i used for the first subresultant. -/
def subresultantMinor {A : Type*} [CommRing A] (P Q : A[X]) (i : Fin 2) : A := Matrix.det
  (Matrix.of fun r c : Fin 29 =>
    (if r.val < 10 then Q*X^r.val else P*X^(r.val-10)).coeff (minorColumn i c))

/-- The first subresultant with the fixed row order used in the manuscript. -/
def firstSubresultant {A : Type*} [CommRing A] (P Q : A[X]) : A[X] :=
  C (subresultantMinor P Q 0) + C (subresultantMinor P Q 1) * X

theorem subresultantMinor_map {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (P Q : A[X]) (i : Fin 2) :
    φ (subresultantMinor P Q i) = subresultantMinor (P.map φ) (Q.map φ) i := by
  unfold subresultantMinor
  rw [φ.map_det]
  congr 1
  ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split <;> simp [← coeff_map]

set_option maxHeartbeats 1500000 in
private theorem minor_bound {P Q : ℝ[X][X]} (hp : TotalLE 12 P) (hq : TotalLE 21 Q) (i : Fin 2) :
    (subresultantMinor P Q i).natDegree ≤ 220 - i.val := by
  let M : Matrix (Fin 29) (Fin 29) ℝ[X] := fun r c =>
    (if r.val < 10 then Q*X^r.val else P*X^(r.val-10)).coeff (minorColumn i c)
  have entry (r c : Fin 29) (ne : M r c ≠ 0) : (M r c).natDegree + minorColumn i c ≤ minorWeight r := by
    dsimp only [M] at ne ⊢
    unfold minorWeight
    by_cases hr : r.val < 10
    · simp only [ite_true, hr] at ne ⊢
      simpa only [one_mul] using (hq.mul (TotalLE.var.pow r.val)).coeff_bound ne
    · simp only [ite_false, hr] at ne ⊢
      simpa only [one_mul] using (hp.mul (TotalLE.var.pow (r.val-10))).coeff_bound ne
  change M.det.natDegree ≤ _
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  by_cases zero : ∃ j, M (σ j) j = 0
  · obtain ⟨j,hj⟩ := zero
    have hz : (∏ l, M (σ l) l) = 0 := Finset.prod_eq_zero (f := fun l => M (σ l) l) (Finset.mem_univ j) hj
    simp [hz]
  push Not at zero
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => entry (σ j) j (zero j))
  rw [Finset.sum_add_distrib,Equiv.sum_comp] at sum
  have weights : ∑ r, minorWeight r = 654 := by decide
  have cols : ∑ c, minorColumn i c = 434+i.val := by fin_cases i <;> decide
  rw [weights,cols] at sum
  have dp := natDegree_prod_le Finset.univ (fun j => M (σ j) j)
  refine (natDegree_mul_le ..).trans ?_
  rw [natDegree_intCast,zero_add]
  omega

/-- Degree bounds for the constant and linear coefficients of the determinantal first subresultant. -/
theorem first_subresultant_degree_bound (lam : Spec5) (i : Fin 2) :
    ((firstSubresultant (HnShift lam) (KnShift lam)).coeff i.val).natDegree ≤ 220 - i.val := by
  have hi (P Q : ℝ[X][X]) : (firstSubresultant P Q).coeff i.val = subresultantMinor P Q i := by
    fin_cases i <;> simp [firstSubresultant,coeff_X]
  rw [hi]
  let t := trace5 lam
  let b := spectrumCoeff lam 2
  let d := spectrumCoeff lam 3
  let e := spectrumCoeff lam 4
  let f := spectrumCoeff lam 5
  have h := HK_total
    (TotalLE.const (f := C (1/2 : ℝ)) (by simp))
    (TotalLE.const (f := C (1/3 : ℝ)) (by simp))
    (TotalLE.const (f := t_u t) (by unfold t_u; compute_degree))
    (TotalLE.const (f := e2_u t b) (by unfold e2_u; compute_degree))
    (TotalLE.const (f := e3_u t b d) (by unfold e3_u; compute_degree))
    (TotalLE.const (f := e4_u t b d e) (by unfold e4_u; compute_degree))
    (TotalLE.const (f := e5_u t b d e f) (by unfold e5_u; compute_degree))
  exact minor_bound h.1 h.2 i

end FirstSubresultant

section TraceFactor

/-- Column j of Mathlib's Sylvester matrix consists of the coefficients of this shift. -/
private def sylColumn (P Q : R[X]) (s : Fin 31) : R[X] :=
  Fin.addCases (m := 11) (n := 20) (fun i => Q*X^(i:ℕ)) (fun i => P*X^(i:ℕ)) s

private theorem sylColumn_coeff {P Q : R[X]} (hp : P.natDegree ≤ 11) (hq : Q.natDegree ≤ 20)
    (i s : Fin 31) : (sylvester P Q 11 20) i s = (sylColumn P Q s).coeff i := by
  induction s using @Fin.addCases 11 20 <;>
    simp only [sylvester,Matrix.of_apply,sylColumn,Fin.addCases_left,Fin.addCases_right,coeff_mul_X_pow',
      Set.mem_Icc] <;> split_ifs <;> first | rfl | omega | (symm;apply coeff_eq_zero_of_natDegree_lt; omega)

private theorem sylColumn_degree {P Q : R[X]} (hp : P.natDegree ≤ 11) (hq : Q.natDegree ≤ 20)
    (s : Fin 31) : (sylColumn P Q s).natDegree < 31 := by
  induction s using @Fin.addCases 11 20 with
  | left i =>
    simpa only [sylColumn,Fin.addCases_left] using
      ((natDegree_mul_le_of_le hq (natDegree_X_pow_le i)).trans_lt (by omega : 20+i.val < 31))
  | right i =>
    simpa only [sylColumn,Fin.addCases_right] using
      ((natDegree_mul_le_of_le hp (natDegree_X_pow_le i)).trans_lt (by omega : 11+i.val < 31))

private theorem fin_linear_eval {M : Type*} [AddCommMonoid M] [Module R M] (g : R[X] →ₗ[R] M)
    (P : R[X]) (hp : P.natDegree < 31) : (∑ i : Fin 31, P.coeff i • g (X^(i:ℕ))) = g P := by
  rw [Fin.sum_univ_eq_sum_range (fun i => P.coeff i • g (X^i))]
  simp_rw [← g.map_smul]
  rw [← map_sum]
  congr 1
  simpa only [smul_eq_C_mul] using (P.as_sum_range_C_mul_X_pow' hp).symm

variable [IsDomain R]

private theorem common_factor_nine {P Q J : R[X]} {t : R} (hp : P.natDegree ≤ 11)
    (hq : Q.natDegree ≤ 20) (hm : J.Monic) (hd : J.natDegree = 9)
    (hP : ∃ A B, P = J*A + C t*B) (hQ : ∃ A B, Q = J*A + C t*B) :
    t^9 ∣ resultant P Q 11 20 := by
  classical
  let T : Matrix (Fin 31) (Fin 31) R := fun i j =>
    if i.val < 9 then ((X^(j:ℕ)) %ₘ J).coeff i else (1 : Matrix (Fin 31) (Fin 31) R) i j
  have small (j : Fin 31) (hj : j.val < 9) : (X^(j:ℕ)) %ₘ J = X^(j:ℕ) :=
    (modByMonic_eq_self_iff hm).2 (by rw [degree_X_pow,degree_eq_natDegree hm.ne_zero,hd]; exact_mod_cast hj)
  have tri : T.IsUpperTriangular := by
    intro i j hij
    dsimp [T]
    split_ifs with hi
    · rw [small j (by change j.val < i.val at hij; omega),coeff_X_pow,ite_eq_right (by change j.val < i.val at hij; omega)]
    · change j < i at hij; simp [ne_of_gt hij]
  have diag : ∀ i, T i i = 1 := by
    intro i; dsimp [T]; split_ifs with h
    · rw [small i h,coeff_X_pow_self]
    · simp
  have ht : T.det = 1 := by rw [Matrix.det_of_isUpperTriangular tri]; simp [diag]
  have hrem (p : R[X]) (h : ∃ A B, p=J*A+C t*B) (n k : ℕ) :
      t ∣ ((p*X^n) %ₘ J).coeff k := by
    obtain ⟨A,B,rfl⟩ := h
    rw [add_mul,mul_assoc,mul_assoc (C t),add_modByMonic,self_mul_modByMonic hm,zero_add,
      ← smul_eq_C_mul,smul_modByMonic,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
    exact dvd_mul_right .. 
  let V := T * sylvester P Q 11 20
  have low (i j : Fin 31) (hi : i.val < 9) : t ∣ V i j := by
    let g := (Polynomial.lcoeff R i).comp (modByMonicHom J)
    have eq := fin_linear_eval g _ (sylColumn_degree hp hq j)
    have hv : V i j = g (sylColumn P Q j) := by
      rw [← eq]; dsimp only [V]; rw [Matrix.mul_apply]; simp only [T,ite_eq_left hi,sylColumn_coeff hp hq,smul_eq_mul]
      apply Finset.sum_congr rfl; intro k _
      exact mul_comm .. 
    rw [hv]
    change t ∣ ((sylColumn P Q j) %ₘ J).coeff i
    induction j using @Fin.addCases 11 20 with
    | left k => simpa only [sylColumn,Fin.addCases_left] using hrem Q hQ k i
    | right k => simpa only [sylColumn,Fin.addCases_right] using hrem P hP k i
  let a (i : Fin 31) := if i.val < 9 then t else 1
  have dd (i j : Fin 31) : a i ∣ V i j := by dsimp [a]; split_ifs with h; exact low i j h; exact one_dvd _
  let W : Matrix (Fin 31) (Fin 31) R := fun i j => (dd i j).choose
  have fac : V = diagonal a * W := Matrix.ext fun i j => by rw [diagonal_mul]; exact (dd i j).choose_spec
  have prod : ∏ i, a i = t^9 := by simp [a,Fin.prod_univ_succ,pow_succ,mul_assoc]
  refine ⟨W.det,?_⟩
  have he := congrArg Matrix.det fac
  simpa only [V,Matrix.det_mul,ht,one_mul,Matrix.det_diagonal,prod,resultant] using he

variable [Algebra ℚ R]

/-- First replace K by K - JH/2. All eleven K columns acquire a trace
factor. The resulting two polynomials share J modulo the trace, so nine
more factors come from projecting onto the monic degree-nine quotient. -/
theorem resultant_trace_factor (t b d e f : R) :
    let h := algebraMap ℚ R (1/2)
    let k := algebraMap ℚ R (1/3)
    t^20 ∣ resultant (Hpoly h k t b d e f) (Kpoly h k t b d e) 11 20 := by
  let h := algebraMap ℚ R (1/2)
  let k := algebraMap ℚ R (1/3)
  let P := Hpoly h k t b d e f
  let Q := Kpoly h k t b d e
  let J := Jn (C h) (C k) X (C t) (C b) (C d) (C e)
  let Z := Zn (C h) X (C t) (C b) (C d)
  let G := G0 X (C t)
  let B := Bn (C h) (C k) X (C t) (C b) (C d)
  let N := Nn (C h) X (C t) (C b) (C d)
  let D := dn (C h) (C k) X (C t) (C b) (C d) (C e)
  let V := Xn (C h) (C k) X (C t) (C b) (C d) (C e)
  let A := G*(N*(C f*G^2-B*C t*(B+N))-X*D)
  let E := D0 X (C t)*J^2-2*B*V*D*G
  let L := C t*E - C h*J*A
  have hP : P + 2*Z*J = C t * A := by
    dsimp only [A]; rw [← mul_assoc]; exact Hn_trace_factor (C h) (C k) X (C t) (C b) (C d) (C e) (C f)
  have hQ : Q + Z*J^2 = C t^2*E := Kn_trace_factor (C h) (C k) X (C t) (C b) (C d) (C e)
  have half : (2:R[X])*C h=1 := by
    rw [← C_ofNat,← C_mul,show 2*h=1 by dsimp [h]; algebra with ℚ,map_one]
  have shift : Q + P*(-C h*J) = C t*L := by
    dsimp only [L]
    linear_combination hQ - C h*J*hP + Z*J^2*half
  have hdeg : J.natDegree ≤ 9 := by
    simp only [J,Jn,dn,Xn,Bn,Nn,pn,Zn,v0,G0,D0]; compute_degree
  have hcoeff : J.coeff 9 = 7680 := by
    simp only [J,Jn,dn,Xn,Bn,Nn,pn,Zn,v0,G0,D0]
    compute_degree <;> try decide
    dsimp only [k]; algebra with ℚ
  let k0 := algebraMap ℚ R (1/7680)
  let M := C k0 * J
  have kk : k0*7680=1 := by dsimp [k0]; algebra with ℚ
  have mdeg : M.natDegree ≤ 9 :=
    (natDegree_C_mul_le ..).trans hdeg
  have mcoeff : M.coeff 9 = 1 := by rw [show M=C k0*J from rfl,coeff_C_mul,hcoeff,kk]
  have meq : J = C (7680:R)*M := by
    dsimp only [M]; rw [← mul_assoc,← C_mul,mul_comm (7680:R) k0,kk,map_one,one_mul]
  have dl : L.natDegree ≤ 20 := by
    simp only [L,A,E,D,V,B,G,N,J,Jn,dn,Xn,Bn,Nn,pn,Zn,v0,G0,D0]
    compute_degree
  have hp := Hpoly_degree_le h k t b d e f
  have hdiv := common_factor_nine (P := P) (Q := L) (t := t) hp dl
    (monic_of_natDegree_le_of_coeff_eq_one 9 mdeg mcoeff)
    (natDegree_eq_of_le_of_coeff_ne_zero mdeg (mcoeff ▸ one_ne_zero))
    (by refine ⟨-2*Z*C 7680,A,?_⟩; linear_combination hP - 2*Z*meq)
    (by refine ⟨-C h*C 7680*A,E,?_⟩; dsimp only [L]; linear_combination -C h*A*meq)
  have dp : (-C h * J).natDegree + 11 ≤ 20 := by
    have := natDegree_mul_le_of_le (show (-C h).natDegree ≤ 0 by simp) hdeg
    omega
  change t^20 ∣ resultant P Q 11 20
  rw [← resultant_add_mul_right P Q (-C h*J) 11 20 dp hp,shift,resultant_C_mul_right]
  obtain ⟨W,hW⟩ := hdiv
  exact ⟨W,by rw [hW,← mul_assoc,← pow_add]⟩

end TraceFactor

/-- Membership in the order-n part of the (X,η)-adic filtration, together
with the pure Xⁿ coefficient modulo η. -/
private structure Jet (η : R) (n : ℕ) (P : R[X]) (c : R) : Prop where
  weight : ∀ i, η^(n-i) ∣ P.coeff i
  residue : η ∣ P.coeff n - c

namespace Jet
variable {η a b : R} {m n : ℕ} {P Q : R[X]}

private theorem low (h : Jet η n P a) {i : ℕ} (hi : i<n) : η ∣ P.coeff i :=
  (dvd_pow_self η (by omega : n-i ≠ 0)).trans (h.weight _)

private theorem lower (h : Jet η n P a) {k : ℕ} (hk : k<n) : Jet η k P 0 :=
  ⟨fun i => (pow_dvd_pow η (by omega : k-i ≤ n-i)).trans (h.weight i),by simpa using h.low hk⟩

private theorem add (p : Jet η n P a) (q : Jet η n Q b) : Jet η n (P+Q) (a+b) := by
  refine ⟨fun i => by rw [coeff_add]; exact dvd_add (p.weight _) (q.weight _), ?_⟩
  rw [coeff_add,add_sub_add_comm]; exact dvd_add p.residue q.residue

private theorem sub (p : Jet η n P a) (q : Jet η n Q b) : Jet η n (P-Q) (a-b) := by
  refine ⟨fun i => by rw [coeff_sub]; exact dvd_sub (p.weight _) (q.weight _), ?_⟩
  rw [coeff_sub,sub_sub_sub_comm]; exact dvd_sub p.residue q.residue

private theorem mul (p : Jet η m P a) (q : Jet η n Q b) : Jet η (m+n) (P*Q) (a*b) := by
  constructor
  · intro i
    rw [coeff_mul]
    apply Finset.dvd_sum
    rintro ⟨j,k⟩ hj
    have h := Finset.mem_antidiagonal.mp hj
    change j+k=i at h
    refine (pow_dvd_pow η (by omega : m+n-i ≤ (m-j)+(n-k))).trans ?_
    rw [pow_add]; exact mul_dvd_mul (p.weight j) (q.weight k)
  · classical
    let F (x : ℕ × ℕ) := P.coeff x.1 * Q.coeff x.2
    have mem : (m,n) ∈ Finset.antidiagonal (m+n) := Finset.mem_antidiagonal.mpr rfl
    rw [coeff_mul]
    change η ∣ (∑ x ∈ Finset.antidiagonal (m+n), F x) - a*b
    rw [← Finset.sum_erase_add _ _ mem,add_sub_assoc]
    apply dvd_add _ (dvd_mul_sub_mul p.residue q.residue)
    apply Finset.dvd_sum
    rintro ⟨j,k⟩ hj
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hj
    have sum := Finset.mem_antidiagonal.mp hmem
    change j+k=m+n at sum
    by_cases h : j<m
    · exact dvd_mul_of_dvd_left (p.low h) _
    · have hk : k<n := by by_contra! h'; exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      exact dvd_mul_of_dvd_right (q.low hk) _

private theorem const (a : R) : Jet η 0 (C a) a := by
  constructor <;> simp

private theorem literal (s : ℕ) : Jet η 0 (s : R[X]) (s : R) := by simpa using const (η := η) (s:R)

private theorem var : Jet η 1 X 1 := by
  constructor
  · intro i; cases i <;> simp
  · simp

private theorem parameter : Jet η 1 (C η) 0 := by
  constructor
  · intro i; cases i <;> simp
  · simp

private theorem sq (p : Jet η n P a) : Jet η (n+n) (P^2) (a^2) := by
  simpa only [pow_two] using p.mul p

end Jet

variable [Algebra ℚ R]
private abbrev rat (q : ℚ) : R := algebraMap ℚ R q

def universalDelta (t b d : R) : R := algebraMap ℚ R (-20/9)*t^3 + 8*t*b - 12*d

private theorem chart_jet (t b d e f : R) :
    let h := rat (R := R) (1/2)
    let k := rat (R := R) (1/3)
    let j := X - C (rat (1/6)*t)
    let η := universalDelta t b d
    Jet η 4 (Hn (C h) (C k) j (C t) (C b) (C d) (C e) (C f)) 0 ∧
    Jet η 7 (Kn (C h) (C k) j (C t) (C b) (C d) (C e)) 0 := by
  let h := rat (R := R) (1/2)
  let k := rat (R := R) (1/3)
  let l := rat (R := R) (1/6)
  let η := universalDelta t b d
  let j : R[X] := X-C (l*t)
  let s := -l*t
  have hj : Jet η 0 j s := by
    simpa [j,s] using (Jet.var (η := η)).lower (k := 0) (by decide) |>.sub (Jet.const (l*t))
  have ht := Jet.const (η := η) t
  have hb := Jet.const (η := η) b
  have he := Jet.const (η := η) e
  have hf := Jet.const (η := η) f
  have ch := Jet.const (η := η) h
  have ck := Jet.const (η := η) k
  have lit := fun n => Jet.literal (η := η) n
  have d0 : D0 j (C t) = 6*X := by
    simp only [D0,j,map_mul]
    have hl : (6:R[X])*C l=1 := by
      rw [← C_ofNat,← C_mul,show 6*l=1 by dsimp [l,rat]; algebra with ℚ,map_one]
    linear_combination -C t*hl
  have hd0 : Jet η 1 (D0 j (C t)) 6 := by rw [d0]; simpa using (lit 6).mul Jet.var
  have g0 := (lit 4).mul hd0
  have v := hj.add (ht.mul ch)
  let zc := rat (2/3)*t^2
  have zz : Zn (C h) j (C t) (C b) (C d) = C η+C zc*X+C (4*t)*X^2 := by
    simp only [Zn,v0,j,η,universalDelta,zc,h,l,rat,map_add,map_sub,map_pow,map_mul,map_ofNat]
    simp only [← Polynomial.algebraMap_apply]
    algebra with ℚ
  have z : Jet η 1 (Zn (C h) j (C t) (C b) (C d)) zc := by
    rw [zz]
    simpa using ((Jet.parameter.add ((Jet.const zc).mul Jet.var)).add
      (((Jet.const (4*t)).mul Jet.var.sq).lower (k := 1) (by decide)))
  have p := ((ht.sq.mul hd0).sub z)
  have nn := (((lit 4).mul hj.sq).mul hd0).sub z
  have n : Jet η 1 (Nn (C h) j (C t) (C b) (C d)) 0 := by
    unfold Nn; convert nn using 1
    dsimp [s,zc,l,rat]; algebra with ℚ
  have bb := (((p.sub (g0.mul hb)).sub ((((lit 2).mul g0).mul hj).mul v)).mul ck)
  let B := Bn (C h) (C k) j (C t) (C b) (C d)
  let bc := ((t^2*6-zc)-4*6*b-2*(4*6)*s*(s+t*h))*k
  have bg : Jet η 1 B bc := bb
  have xx := ((((bg.add ((g0.mul hj).mul v)).sq.sub ((z.mul g0).mul v.sq)).sub (p.mul bg)).add bg.sq).sub (he.mul g0.sq)
  let V := Xn (C h) (C k) j (C t) (C b) (C d) (C e)
  let xc := (bc+4*6*s*(s+t*h))^2-zc*(4*6)*(s+t*h)^2-(t^2*6-zc)*bc+bc^2-e*(4*6)^2
  have xg : Jet η 2 V xc := xx
  have dd := (bg.add n).mul ((bg.mul n).add xg)
  have jj := dd.add (((lit 2).mul bg).mul (xg.sub n.sq))
  have dd' : Jet η 3 (dn (C h) (C k) j (C t) (C b) (C d) (C e)) (bc*xc) := by simpa only [dn,zero_add,add_zero,mul_zero,B,V] using dd
  have jj' : Jet η 3 (Jn (C h) (C k) j (C t) (C b) (C d) (C e)) (3*bc*xc) := by
    unfold Jn; convert jj using 1 <;> first | rfl | ring
  have hfirst := ((ht.mul n).mul ((hf.mul g0.sq).sub ((bg.mul ht).mul (bg.add n)))).mul g0
  have hsecond := (((lit 4).mul bg).mul z).mul (xg.sub n.sq)
  have H := (hfirst.sub hsecond).sub (dd'.mul (((ht.mul hj).mul g0).add ((lit 2).mul z)))
  have K := (p.mul jj'.sq).sub ((((((lit 2).mul bg).mul xg).mul ht.sq).mul dd').mul g0)
  constructor
  · unfold Hn; convert H using 1 <;> first | rfl | (dsimp only [zc,s,l,rat]; algebra with ℚ)
  · unfold Kn; convert K using 1 <;> first | rfl | (dsimp only [zc,rat]; algebra with ℚ)

def universalResultant (t b d e f : R) : R :=
  resultant (Hpoly (algebraMap ℚ R (1/2)) (algebraMap ℚ R (1/3)) t b d e f)
    (Kpoly (algebraMap ℚ R (1/2)) (algebraMap ℚ R (1/3)) t b d e) 11 20

private theorem universalResultant_map {T : Type*} [CommRing T] [Algebra ℚ T] (φ : R →+* T)
    (t b d e f : R) : φ (universalResultant t b d e f) = universalResultant (φ t) (φ b) (φ d) (φ e) (φ f) := by
  unfold universalResultant
  rw [← resultant_map_map,Hpoly_map,Kpoly_map]
  apply congrArg₂ (fun P Q : T[X] => resultant P Q 11 20) <;> simp only [RingHom.map_rat_algebraMap]

section Chart
variable [IsDomain R] [CharZero R]

private def chartH (t b d e f : R) : R[X] :=
  (Hpoly (algebraMap ℚ R (1/2)) (algebraMap ℚ R (1/3)) t b d e f).taylor (-(rat (1/6)*t))
private def chartK (t b d e : R) : R[X] :=
  (Kpoly (algebraMap ℚ R (1/2)) (algebraMap ℚ R (1/3)) t b d e).taylor (-(rat (1/6)*t))

private theorem chart_data (t b d e f : R) (ht : t ≠ 0) :
    let η := universalDelta t b d
    let P := chartH t b d e f
    let Q := chartK t b d e
    P.natDegree = 11 ∧ Q.natDegree = 20 ∧ resultant P Q 11 20 = universalResultant t b d e f ∧
    (∀ i, η^Sylvester.coeffWeight 4 i ∣ P.coeff i) ∧ (∀ i, η^Sylvester.coeffWeight 7 i ∣ Q.coeff i) := by
  let h := rat (R := R) (1/2)
  let k := rat (R := R) (1/3)
  let a := -(rat (1/6)*t)
  let H := Hpoly h k t b d e f
  let K := Kpoly h k t b d e
  have kk : 3*k=1 := by dsimp [k,rat]; algebra with ℚ
  have hd : H.natDegree=11 := natDegree_eq_of_le_of_coeff_ne_zero (Hpoly_degree_le ..)
    (by rw [Hpoly_coeff_top _ _ _ _ _ _ _ kk]; exact mul_ne_zero (by norm_num) ht)
  have kd : K.natDegree=20 := natDegree_eq_of_le_of_coeff_ne_zero (Kpoly_degree_le ..)
    (by rw [Kpoly_coeff_top _ _ _ _ _ _ kk]; exact mul_ne_zero (by norm_num) ht)
  have hh := natDegree_taylor H a
  have hk := natDegree_taylor K a
  have resEq := resultant_taylor H K a
  rw [hh,hk,hd,kd] at resEq
  refine ⟨hh.trans hd,hk.trans kd,resEq,?_⟩
  obtain ⟨jH,jK⟩ := chart_jet t b d e f
  have hP : chartH t b d e f = Hn (C h) (C k) (X-C (rat (1/6)*t)) (C t) (C b) (C d) (C e) (C f) := by
    simp only [chartH,taylor_apply,Hpoly,Hn,dn,Xn,Bn,Nn,pn,Zn,G0,D0,v0,sub_comp,add_comp,mul_comp,
      pow_comp,X_comp,C_comp,ofNat_comp,Nat.cast_ofNat,map_neg,← sub_eq_add_neg,h,k,rat]
  have hQ : chartK t b d e = Kn (C h) (C k) (X-C (rat (1/6)*t)) (C t) (C b) (C d) (C e) := by
    simp only [chartK,taylor_apply,Kpoly,Kn,Jn,dn,Xn,Bn,Nn,pn,Zn,G0,D0,v0,sub_comp,add_comp,mul_comp,
      pow_comp,X_comp,C_comp,ofNat_comp,Nat.cast_ofNat,map_neg,← sub_eq_add_neg,h,k,rat]
  rw [hP,hQ]
  exact ⟨Sylvester.coeffWeight_dvd _ _ _ jH.weight (by simpa only [sub_zero] using jH.residue),
    Sylvester.coeffWeight_dvd _ _ _ jK.weight (by simpa only [sub_zero] using jK.residue)⟩

/-- The extra pure-coefficient cancellations contribute the 29th power. -/
private theorem delta_dvd (t b d e f : R) (ht : t ≠ 0) (hη : universalDelta t b d ≠ 0) :
    universalDelta t b d ^ 29 ∣ universalResultant t b d e f := by
  obtain ⟨_,_,eq,hp,hq⟩ := chart_data t b d e f ht
  rw [← eq]
  apply sylvester_valuation_4_7 _ hη
  · intro i; by_cases hi : i=4
    · simp [hi]
    · simpa [Sylvester.coeffWeight,hi] using hp i
  · intro i; by_cases hi : i=7
    · simp [hi]
    · simpa [Sylvester.coeffWeight,hi] using hq i
  · simpa [Sylvester.coeffWeight] using hp 4
  · simpa [Sylvester.coeffWeight] using hq 7

/-- Keep δ indeterminate while extracting both factors. Specialization at the
end includes inputs at which both factors vanish. -/
theorem universal_resultant_factors (t b d e f : R) :
    t^20 * universalDelta t b d ^ 29 ∣ universalResultant t b d e f := by
  by_cases ht : t=0
  · have he := resultant_trace_factor t b d e f
    simpa [ht,universalResultant] using he
  let d' : R[X] := (C (rat (-20/9)*t^3+8*t*b)-X) * C (rat (1/12))
  have deltaX : universalDelta (C t) (C b) d' = X := by
    simp only [universalDelta,d',rat,map_add,map_mul,map_pow,map_ofNat,← Polynomial.algebraMap_apply]
    algebra with ℚ
  let U := universalResultant (C t) (C b) d' (C e) (C f)
  obtain ⟨V,hV⟩ : (C t)^20 ∣ U := resultant_trace_factor .. 
  have hX := delta_dvd (C t) (C b) d' (C e) (C f) (C_ne_zero.mpr ht) (deltaX ▸ X_ne_zero)
  change universalDelta (C t) (C b) d' ^ 29 ∣ U at hX
  rw [deltaX,hV,← C_pow,X_pow_dvd_iff] at hX
  have remn : X^29 ∣ V := X_pow_dvd_iff.mpr (fun i hi => by
    have he := hX i hi
    rwa [coeff_C_mul,mul_eq_zero,or_iff_right (pow_ne_zero 20 ht)] at he)
  obtain ⟨W,hW⟩ := remn
  let η := universalDelta t b d
  have back : d'.eval η = d := by
    simp only [d',eval_mul,eval_C,eval_sub,eval_X,η,universalDelta,rat]; algebra with ℚ
  have final := congrArg (evalRingHom η) hV
  change (evalRingHom η) (universalResultant _ _ _ _ _) = _ at final
  rw [universalResultant_map,hW] at final
  simp only [coe_evalRingHom,eval_C,back,eval_mul,eval_pow,eval_X] at final
  exact ⟨W.eval η,by simpa [mul_assoc,η] using final⟩

end Chart
open Sylvester

/-- Replace the last k columns by weighted evaluations. On the last k rows
the change of basis is a Vandermonde matrix with nonzero column multipliers. -/
private theorem evaluation_columns {k : ℕ} (hk : k ≤ 20) (z : Fin k → ℝ)
    (inj : Function.Injective z) (nz : ∀ j, z j ≠ 0) (η : ℝ[X]) :
    let n := 31-k
    let e : Fin n ⊕ Fin k ≃ Fin 31 := finSumFinEquiv.trans (finCongr (by dsimp [n]; omega))
    let T : Matrix (Fin 31) (Fin 31) ℝ[X] := fun i j => (e.symm j).elim
      (fun l => (1 : Matrix (Fin 31) (Fin 31) ℝ[X]) i (e (.inl l)))
      (fun r => η^(11-colWeight i)*C (z r)^(i:ℕ))
    IsUnit T.det := by
  dsimp only
  let n := 31-k
  let e : Fin n ⊕ Fin k ≃ Fin 31 := finSumFinEquiv.trans (finCongr (by dsimp [n]; omega))
  let T : Matrix (Fin 31) (Fin 31) ℝ[X] := fun i j => (e.symm j).elim
    (fun l => (1 : Matrix (Fin 31) (Fin 31) ℝ[X]) i (e (.inl l)))
    (fun r => η^(11-colWeight i)*C (z r)^(i:ℕ))
  change IsUnit T.det
  let U : Matrix (Fin n) (Fin k) ℝ[X] := fun i j => T (e (.inl i)) (e (.inr j))
  let V : Matrix (Fin k) (Fin k) ℝ := (vandermonde z)ᵀ * diagonal (fun j => (z j)^n)
  have eq : T.submatrix e e = fromBlocks 1 U 0 ((C : ℝ →+* ℝ[X]).mapMatrix V) := by
    apply Matrix.ext
    rintro (i|i) (j|j)
    · change T (e (.inl i)) (e (.inl j)) = (1 : Matrix (Fin n) (Fin n) ℝ[X]) i j
      simp [T,Matrix.one_apply]
    · rfl
    · change T (e (.inr i)) (e (.inl j)) = 0
      simp [T,Matrix.one_apply]
    · change T (e (.inr i)) (e (.inr j)) = C (V i j)
      simp only [T,e.symm_apply_apply,Sum.elim_inr,V,Matrix.mul_diagonal,
        Matrix.transpose_apply,vandermonde_apply,map_mul,map_pow]
      have ei : (e (.inr i)).val = n+i.val := rfl
      simp [colWeight,ei,n,show 11 ≤ 31-k+i.val by omega,pow_add,mul_comm]
  have nv : V.det ≠ 0 := by
    simp only [V,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal]
    exact mul_ne_zero (det_vandermonde_ne_zero_iff.mpr inj) (Finset.prod_ne_zero_iff.mpr
      (fun i _ => pow_ne_zero _ (nz i)))
  rw [← Matrix.det_submatrix_equiv_self e T,eq,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,
    one_mul,← RingHom.map_det]
  exact nv.isUnit.map C

/-- The weighted evaluation columns are divisible by w; division leaves the
extra η in the first eleven rows. Thus the two multiplicities add even
when w divides η to order greater than one. -/
private theorem chart_fiber_divisibility {k : ℕ} (hk : k ≤ 20) (z : Fin k → ℝ)
    (inj : Function.Injective z) (nz : ∀ j, z j ≠ 0) (w η : ℝ[X]) (nη : η ≠ 0)
    (P Q : ℝ[X][X]) (dh : P.natDegree ≤ 11) (dk : Q.natDegree ≤ 20)
    (hp : ∀ i, η^coeffWeight 4 i ∣ P.coeff i) (hq : ∀ i, η^coeffWeight 7 i ∣ Q.coeff i)
    (hpw : ∀ j, w ∣ P.eval (C (z j))) (hqw : ∀ j, w ∣ Q.eval (C (z j))) :
    η^29*w^k ∣ resultant P Q 11 20 := by
  classical
  let n := 31-k
  let e : Fin n ⊕ Fin k ≃ Fin 31 := finSumFinEquiv.trans (finCongr (by dsimp [n]; omega))
  let T : Matrix (Fin 31) (Fin 31) ℝ[X] := fun i j => (e.symm j).elim
    (fun l => (1 : Matrix (Fin 31) (Fin 31) ℝ[X]) i (e (.inl l)))
    (fun r => η^(11-colWeight i)*C (z r)^(i:ℕ))
  have ht : IsUnit T.det := evaluation_columns hk z inj nz η
  let M := scaledSylvester η P Q hp hq
  let row (i : Fin 31) := sylColumn P Q (rowOrder i)
  have hdvd (i : Fin 31) (r : Fin k) : w ∣ (row i).eval (C (z r)) := by
    dsimp only [row,sylColumn]
    generalize rowOrder i = s
    induction s using @Fin.addCases 11 20 <;>
      simp only [Fin.addCases_left,Fin.addCases_right,eval_mul] <;>
      first | exact dvd_mul_of_dvd_left (hpw r) _ | exact dvd_mul_of_dvd_left (hqw r) _
  have hw (i : Fin 31) : rowWeight i ≤ 11 := by
    have h : ∀ i : Fin 31, rowWeight i ≤ 11 := by decide
    exact h i
  have entry (i c : Fin 31) :
      M i c * η^(11-colWeight c) = η^(11-rowWeight i) * (row i).coeff c := by
    have he := congrFun (congrFun (sylvester_scaling η P Q hp hq) i) c
    rw [diagonal_mul,mul_diagonal] at he
    change η^rowWeight i*M i c = (sylvester P Q 11 20) c (rowOrder i)*η^colWeight c at he
    rw [sylColumn_coeff dh dk] at he
    apply mul_left_cancel₀ (pow_ne_zero (rowWeight i) nη)
    rw [← mul_assoc,he,mul_assoc,← pow_add,Nat.add_sub_of_le (show colWeight c ≤ 11 from min_le_right ..),
      ← mul_assoc,← pow_add,Nat.add_sub_of_le (hw i),mul_comm]
  have left (i : Fin 31) (l : Fin n) : (M*T) i (e (.inl l)) = M i (e (.inl l)) := by
    rw [Matrix.mul_apply]
    simpa only [T,e.symm_apply_apply,Sum.elim_inl] using
      (show ∑ c, M i c * (1 : Matrix (Fin 31) (Fin 31) ℝ[X]) c (e (.inl l)) = _ by
        simp only [← Matrix.mul_apply,Matrix.mul_one])
  have right (i : Fin 31) (r : Fin k) : (M*T) i (e (.inr r)) =
      η^(11-rowWeight i) * (row i).eval (C (z r)) := by
    rw [Matrix.mul_apply]
    simp only [T,e.symm_apply_apply,Sum.elim_inr,← mul_assoc,entry]
    simp_rw [mul_assoc]; rw [← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j => (row i).coeff j*C (z r)^j),
      eval_eq_sum_range' (sylColumn_degree dh dk (rowOrder i))]
  let g (j : Fin 31) : ℝ[X] := (e.symm j).elim (fun _ => 1) (fun _ => w)
  let B : Matrix (Fin 31) (Fin 31) ℝ[X] := fun i j => (e.symm j).elim
    (fun l => M i (e (.inl l))) (fun r => η^(11-rowWeight i)*(hdvd i r).choose)
  have fac : M*T = B * diagonal g := by
    apply Matrix.ext
    intro i j
    obtain ⟨l|r,rfl⟩ := e.surjective j
    · rw [left,Matrix.mul_diagonal]; simp [B,g]
    · rw [Matrix.mul_diagonal,right,(hdvd i r).choose_spec]
      simp [B,g,mul_comm,mul_left_comm]
  have prod : ∏ i,g i = w^k := by rw [← e.prod_comp]; simp [g,Fintype.prod_sum_type]
  have extra : η ∣ B.det := by
    apply dvd_det_of_supported
    intro i j hi hj
    obtain ⟨l|r,rfl⟩ := e.surjective j
    · simpa only [B,e.symm_apply_apply,Sum.elim_inl] using scaledSylvester_supported η P Q hp hq i _ hi hj
    · simp only [B,e.symm_apply_apply,Sum.elim_inr]
      have low : ∀ i : Fin 31, i.val < 11 → rowWeight i < 11 := by decide
      exact dvd_mul_of_dvd_left (dvd_pow_self η (by have := low i hi; omega)) _
  have div : η*w^k ∣ M.det := by
    apply ht.dvd_mul_right.mp
    rw [← Matrix.det_mul,fac,Matrix.det_mul,Matrix.det_diagonal,prod]
    exact mul_dvd_mul_right extra _
  obtain ⟨c,hc⟩ := div
  have detEq := sylvester_scaling_det η nη P Q hp hq
  change (SylvesterMatrix P Q).det = η^28*M.det at detEq
  rw [hc] at detEq
  have h : η^29*w^k ∣ (SylvesterMatrix P Q).det := ⟨c,detEq.trans (by ring)⟩
  rw [SylvesterMatrix,Matrix.det_permute,Matrix.det_transpose] at h
  exact ((Equiv.Perm.sign rowOrder).isUnit.map (Int.castRingHom ℝ[X])).dvd_mul_left.mp h

section SpectrumProjection
variable (lam : Spec5)
local notation "T" => t_lam lam
local notation "B" => e2_u (trace5 lam) (spectrumCoeff lam 2)
local notation "D" => e3_u (trace5 lam) (spectrumCoeff lam 2) (spectrumCoeff lam 3)
local notation "E" => e4_u (trace5 lam) (spectrumCoeff lam 2) (spectrumCoeff lam 3) (spectrumCoeff lam 4)
local notation "F" => e5_u (trace5 lam) (spectrumCoeff lam 2) (spectrumCoeff lam 3) (spectrumCoeff lam 4) (spectrumCoeff lam 5)

private theorem universal_at_spectrum : universalResultant T B D E F = R_lam lam := by
  unfold universalResultant R_lam HnShift KnShift
  apply congrArg₂ (fun P Q : ℝ[X][X] => resultant P Q 11 20) <;> norm_num [Polynomial.algebraMap_apply,t_lam]

private theorem delta_at_spectrum : universalDelta T B D = delta_lam lam := by
  apply Polynomial.funext
  intro u
  simp [universalDelta,Polynomial.algebraMap_apply,delta_lam,t_lam,t_u,e2_u,e3_u,delta]
  ring

theorem R_lam_factors : T^20 * (delta_lam lam)^29 ∣ R_lam lam := by
  rw [← universal_at_spectrum,← delta_at_spectrum]
  exact universal_resultant_factors .. 

private theorem t_nonzero : T ≠ 0 := fun h => by simpa [h] using natDegree_t_lam lam
private theorem delta_nonzero : delta_lam lam ≠ 0 := fun h => by simpa [h] using natDegree_delta_lam lam

theorem R_lam_eq_factors_mul : R_lam lam = T^20 * (delta_lam lam)^29 * S_lam lam :=
  (EuclideanDomain.mul_div_cancel' (mul_ne_zero (pow_ne_zero _ (t_nonzero lam)) (pow_ne_zero _ (delta_nonzero lam)))
    (R_lam_factors lam)).symm

theorem S_lam_ne_zero : S_lam lam ≠ 0 := right_ne_zero_of_mul ((R_lam_eq_factors_mul lam) ▸ R_lam_ne_zero lam)

theorem S_lam_natDegree : (S_lam lam).natDegree = 144 := by
  have h := congrArg natDegree (R_lam_eq_factors_mul lam)
  rw [(R_lam_top lam).1,natDegree_mul (mul_ne_zero (pow_ne_zero _ (t_nonzero lam)) (pow_ne_zero _ (delta_nonzero lam)))
    (S_lam_ne_zero lam),natDegree_mul (pow_ne_zero _ (t_nonzero lam)) (pow_ne_zero _ (delta_nonzero lam)),
    natDegree_pow,natDegree_pow,natDegree_t_lam,natDegree_delta_lam] at h
  omega

private theorem fiber_H (u : ℝ) :
    (HnShift lam).map (evalRingHom u) =
      Hpoly (1/2) (1/3) (trace5 lam-5*u) (spectrumCoeff (shiftSpectrum lam u) 2)
        (spectrumCoeff (shiftSpectrum lam u) 3) (spectrumCoeff (shiftSpectrum lam u) 4)
        (spectrumCoeff (shiftSpectrum lam u) 5) := by
  obtain ⟨b,d,e,f⟩ := shift_values lam u
  unfold HnShift
  rw [Hpoly_map]
  simp only [coe_evalRingHom,eval_C,t_u,eval_sub,eval_mul,eval_X,eval_ofNat,b,d,e,f]

private theorem fiber_K (u : ℝ) :
    (KnShift lam).map (evalRingHom u) =
      Kpoly (1/2) (1/3) (trace5 lam-5*u) (spectrumCoeff (shiftSpectrum lam u) 2)
        (spectrumCoeff (shiftSpectrum lam u) 3) (spectrumCoeff (shiftSpectrum lam u) 4) := by
  obtain ⟨b,d,e,_⟩ := shift_values lam u
  unfold KnShift
  rw [Kpoly_map]
  simp only [coe_evalRingHom,eval_C,t_u,eval_sub,eval_mul,eval_X,eval_ofNat,b,d,e]

private theorem fiber_roots {u j : ℝ} (h : AdmissiblePair lam u j) :
    ((HnShift lam).map (evalRingHom u)).eval j = 0 ∧ ((KnShift lam).map (evalRingHom u)).eval j = 0 := by
  rw [fiber_H,fiber_K,eval_Hpoly,eval_Kpoly]
  exact ⟨h.2.2.2.1,h.2.2.2.2.1⟩

/-- Every finite selection of distinct points in a single fiber consumes its
cardinality in the quotient. There is no restriction on the order of δ. -/
theorem admissible_fiber_card_le (u : ℝ) (J : Finset ℝ) (allj : ∀ j ∈ J, AdmissiblePair lam u j) :
    J.card ≤ (S_lam lam).rootMultiplicity u := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | ⟨j₀,h₀⟩
  · simp
  have ht : 0 < trace5 lam-5*u := by linarith [(allj j₀ h₀).2.1]
  have deg : ((HnShift lam).map (evalRingHom u)).natDegree = 11 := by rw [fiber_H]; exact Hpoly_degree _ _ _ _ ht.ne'
  have nH : (HnShift lam).map (evalRingHom u) ≠ 0 := fun h => by simp [h] at deg
  have hjcard : J.card ≤ 11 := by
    rw [← deg]
    exact card_le_degree_of_subset_roots (fun j hj => (mem_roots nH).2 (fiber_roots lam (allj j hj)).1)
  let a := -(rat (1/6)*T)
  let P := chartH T B D E F
  let Q := chartK T B D E
  let η := delta_lam lam
  let w : ℝ[X] := X-C u
  obtain ⟨dp,dq,det,hp,hq⟩ := chart_data T B D E F (t_nonzero lam)
  rw [delta_at_spectrum] at hp hq
  rw [universal_at_spectrum] at det
  have ep : P = (HnShift lam).taylor a := by
    dsimp only [P,chartH,HnShift,a,rat,t_lam]; norm_num [Polynomial.algebraMap_apply]
  have eq : Q = (KnShift lam).taylor a := by
    dsimp only [Q,chartK,KnShift,a,rat,t_lam]; norm_num [Polynomial.algebraMap_apply]
  let list := J.equivFin.symm
  let z (i : Fin J.card) : ℝ := ((list i : J) : ℝ) - a.eval u
  have jmem (i : Fin J.card) : AdmissiblePair lam u (list i) := allj _ (list i).2
  have ae : a.eval u = -(trace5 lam-5*u)/6 := by
    simp [a,rat,Polynomial.algebraMap_apply,t_lam,t_u]; ring
  have nz (i : Fin J.card) : z i ≠ 0 := by dsimp only [z]; rw [ae]; linarith [(jmem i).2.2.1]
  have iz : Function.Injective z := fun i j he => list.injective (Subtype.ext (sub_left_inj.mp he))
  have eval_shift (G : ℝ[X][X]) (i : Fin J.card) :
      (evalRingHom u) ((G.taylor a).eval (C (z i))) = ((G.map (evalRingHom u)).eval (list i : ℝ)) := by
    rw [← eval_map_apply,map_taylor,taylor_apply,eval_comp]
    simp [z]
  have div := chart_fiber_divisibility (by omega : J.card ≤ 20) z iz nz w η (delta_nonzero lam) P Q
    dp.le dq.le hp hq
    (fun i => dvd_iff_isRoot.mpr (show (evalRingHom u) (P.eval (C (z i))) = 0 by
      rw [ep,eval_shift]; exact (fiber_roots lam (jmem i)).1))
    (fun i => dvd_iff_isRoot.mpr (show (evalRingHom u) (Q.eval (C (z i))) = 0 by
      rw [eq,eval_shift]; exact (fiber_roots lam (jmem i)).2))
  change η^29*w^J.card ∣ resultant (chartH T B D E F) (chartK T B D E) 11 20 at div
  rw [det,R_lam_eq_factors_mul] at div
  have ne : η^29 ≠ 0 := pow_ne_zero _ (delta_nonzero lam)
  have cancel : w^J.card ∣ T^20*S_lam lam := by
    obtain ⟨W,hW⟩ := div
    exact ⟨W,mul_left_cancel₀ ne (by calc
      η^29*(T^20*S_lam lam) = T^20*η^29*S_lam lam := by ring
      _ = _ := hW.trans (by ring))⟩
  have nT := pow_ne_zero 20 (t_nonzero lam)
  have lower := (le_rootMultiplicity_iff (mul_ne_zero nT (S_lam_ne_zero lam))).2 cancel
  have nonroot : ¬IsRoot (T^20) u := by
    change eval u (_^20) ≠ 0
    simpa [t_lam,t_u] using pow_ne_zero 20 ht.ne'
  rwa [rootMultiplicity_mul (mul_ne_zero nT (S_lam_ne_zero lam)),rootMultiplicity_eq_zero nonroot,zero_add] at lower

theorem admissible_fiber_multiplicity (u : ℝ) :
    {j | AdmissiblePair lam u j}.Finite ∧
      {j | AdmissiblePair lam u j}.ncard ≤ (S_lam lam).rootMultiplicity u := by
  classical
  have hf : {j | AdmissiblePair lam u j}.Finite := by
    by_contra h
    obtain ⟨J,sub,card⟩ := Set.Infinite.exists_subset_card_eq h ((S_lam lam).rootMultiplicity u+1)
    have := admissible_fiber_card_le lam u J (fun _ hj => sub hj)
    omega
  exact ⟨hf,by rw [Set.ncard_eq_toFinset_card _ hf]; exact admissible_fiber_card_le lam u hf.toFinset (by simp)⟩

/-- Summing the fiber multiplicities counts pairs, including all fibers at δ = 0. -/
theorem admissible_pairs_finite_le_144 (_ht : 0 < trace5 lam) :
    {p : ℝ × ℝ | AdmissiblePair lam p.1 p.2}.Finite ∧
    {p : ℝ × ℝ | AdmissiblePair lam p.1 p.2}.ncard ≤ 144 := by
  classical
  let A := {p : ℝ × ℝ | AdmissiblePair lam p.1 p.2}
  have bound (L : Finset (ℝ × ℝ)) (sub : (L : Set _) ⊆ A) : L.card ≤ 144 := by
    let p := S_lam lam
    let U := L.image Prod.fst ∪ p.roots.toFinset
    have counts : L.card = ∑ u ∈ U, (L.filter (fun a => a.1 = u)).card :=
      Finset.card_eq_sum_card_fiberwise (fun a ha => Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
    rw [counts]
    calc
      _ ≤ ∑ u ∈ U, p.roots.count u := by
        apply Finset.sum_le_sum
        intro u _
        let fiber := L.filter (fun a => a.1=u)
        have inj : Set.InjOn Prod.snd (fiber : Set (ℝ × ℝ)) := by
          intro a ha b hb eq
          exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) eq
        have hj : ∀ j ∈ fiber.image Prod.snd, AdmissiblePair lam u j := by
          rintro j hj
          obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
          rw [← (Finset.mem_filter.mp ha).2]
          exact sub (Finset.mem_filter.mp ha).1
        rw [count_roots]
        simpa [Finset.card_image_of_injOn inj] using admissible_fiber_card_le lam u _ hj
      _ = p.roots.card := Multiset.sum_count_eq_card (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
      _ ≤ p.natDegree := card_roots' _
      _ = 144 := S_lam_natDegree lam
  have hf : A.Finite := by
    by_contra h
    obtain ⟨L,sub,card⟩ := Set.Infinite.exists_subset_card_eq h 145
    have := bound L sub
    omega
  exact ⟨hf, by rw [Set.ncard_eq_toFinset_card _ hf]; exact bound hf.toFinset (by simp)⟩
end SpectrumProjection

end
end Sniep5
