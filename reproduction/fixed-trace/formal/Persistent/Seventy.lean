module
public import Persistent.Affine
@[expose] public section
namespace Persistent.Change
open Polynomial
noncomputable section
variable (U Q T z i : ℝ)

theorem transform_res (hu : 2 < U) (hz : U < z) (hi : (3*U-1)*i=1) :
    4^4*Weighted.res U Q T (1/2) z 1=((3*U-1)*s z)^28*
      resultant (F U Q T z i (1/3)) (G U Q T z i (1/3)) 7 4 := by
  let f := Weighted.F U Q T (1/2) z 1
  let g := Weighted.G U Q T (1/2) z 1
  let k := -(3*U-1)
  let r := H U Q T z i
  have hv : v z i ≠ 0 := by
    have ip : 0 < i := pos_of_mul_pos_right (by linarith : 0 < (3*U-1)*i) (by linarith)
    exact mul_ne_zero (neg_ne_zero.mpr (show s z ≠ 0 by unfold s; linarith)) ip.ne'
  have kv : k*v z i=s z := by unfold k v; linear_combination s z*hi
  obtain ⟨df,dg⟩ := deg_pair U Q T z i hu hz hi
  have ef : C 4*f.taylor r=C (k^7)*(F U Q T z i (1/3)).scaleRoots (v z i) := by
    apply Polynomial.funext
    intro y
    obtain ⟨x,rfl⟩ : ∃ x, y=v z i*x := ⟨y/v z i,by field_simp⟩
    rw [eval_mul,eval_C,taylor_eval,add_comm (v z i*x),eval_mul,eval_C,
      scaleRoots_eval_mul,df,(transform U Q T z i x hi).1,← kv]; ring
  have eg : g.taylor r=C (k^4)*(G U Q T z i (1/3)).scaleRoots (v z i) := by
    apply Polynomial.funext
    intro y
    obtain ⟨x,rfl⟩ : ∃ x, y=v z i*x := ⟨y/v z i,by field_simp⟩
    rw [taylor_eval,add_comm (v z i*x),eval_mul,eval_C,
      scaleRoots_eval_mul,dg,(transform U Q T z i x hi).2,← kv]; ring
  have tr := resultant_taylor f g r
  obtain ⟨hf,hg⟩ := Weighted.true_degrees U Q T z hu hz
  change f.natDegree=7 at hf
  change g.natDegree=4 at hg
  rw [natDegree_taylor,natDegree_taylor,hf,hg] at tr
  have sc := resultant_scaleRoots (F U Q T z i (1/3)) (G U Q T z i (1/3)) (v z i)
  rw [natDegree_scaleRoots,natDegree_scaleRoots,df,dg] at sc
  change 4^4*resultant f g 7 4=_
  rw [← tr,← resultant_C_mul_left,ef,eg,resultant_C_mul_left,resultant_C_mul_right,sc,← kv]
  unfold k; ring

def invB (u : ℝ) := (3*u-1)⁻¹
def res70 := Centered.res (a (C U) X (C (invB U)))
  (b (C U) (C Q) (C T) X (C (invB U)) (C (1/3)))
  (c (C U) (C Q) (C T) X (C (invB U)) (C (1/3)))
  (d (C U) (C Q) (C T) X (C (invB U)) (C (1/3)))
  (e (C U) (C Q) (C T) X (C (invB U))) (h (C T) X (C (invB U))) X

theorem eval70 :
    (res70 U Q T).eval z=resultant (F U Q T z (invB U) (1/3)) (G U Q T z (invB U) (1/3)) 7 4 := by
  change evalRingHom z _=_
  rw [res70,Centered.map_res _ _ _ _ _ _ _ _ (fun x => ⟨C x,eval_C⟩)]
  simp only [coe_evalRingHom,a,b,c,d,e,h,H,s,v,eval_C,eval_X,eval_mul,eval_neg,eval_sub,eval_add,
    eval_pow,eval_ofNat,eval_one]
  rfl

theorem invB_eq (hu : 2 < U) : (3*U-1)*invB U=1 := mul_inv_cancel₀ (by linarith)

theorem identity (hu : 2 < U) : C (4^4)*Weighted.raw U Q T=
    (C (3*U-1)*(6*X-2))^28*res70 U Q T := by
  apply eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite U).mono ?_
  intro y hy
  change eval y (_*_) = eval y (_*_)
  rw [eval_mul,eval_C,Weighted.eval_raw,eval_mul,eval_pow,eval_mul,eval_C,eval_sub,eval_ofNat,
    eval_mul,eval_ofNat,eval_X,eval70]
  have t := transform_res U Q T y (invB U) hu hy (invB_eq U hu)
  rw [Weighted.res,Weighted.fiberF,Weighted.fiberG] at t
  exact t

theorem degree70 (hu : 2 < U) : (res70 U Q T).natDegree=70 := by
  have h := identity U Q T hu
  have n : Weighted.raw U Q T ≠ 0 := by
    intro eq
    have bad := Weighted.degree98 U Q T hu
    simp [eq] at bad
  have ne : C (4^4 : ℝ)*Weighted.raw U Q T ≠ 0 := mul_ne_zero (by simp) n
  rw [h] at ne
  have hn := left_ne_zero_of_mul ne
  have hr := right_ne_zero_of_mul ne
  have ht : (C (3*U-1)*(6*X-2) : ℝ[X]).natDegree=1 := by
    rw [natDegree_C_mul (by linarith : 3*U-1 ≠ 0)]
    compute_degree; norm_num
  have de := congrArg natDegree h
  rw [natDegree_C_mul (by norm_num : (4:ℝ)^4 ≠ 0),Weighted.degree98 U Q T hu,
    natDegree_mul hn hr,natDegree_pow,ht] at de
  omega
end
end Persistent.Change
