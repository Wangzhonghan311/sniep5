module
public import Persistent.Quotient
@[expose] public section
namespace Persistent.Change
open Polynomial
noncomputable section
variable (U Q T z : ℝ)

def node (y : ℝ) := (y-H U Q T z (invB U))/v z (invB U)
theorem speed (hu : 2 < U) (hz : 1/2 < z) : v z (invB U) ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (by unfold s; linarith)) (positive_inv U hu).ne'

theorem back (hu : 2 < U) (hz : 1/2 < z) (y : ℝ) :
    H U Q T z (invB U)+v z (invB U)*node U Q T z y=y := by
  unfold node; rw [mul_div_cancel₀ _ (speed U z hu hz)]; ring

theorem node_injective (hu : 2 < U) (hz : 1/2 < z) : Function.Injective (node U Q T z) :=
  Function.LeftInverse.injective (g := fun x => H U Q T z (invB U)+v z (invB U)*x)
    (back U Q T z hu hz)

theorem specialized (x : ℝ) (ef : (F U Q T z (invB U) (1/3)).eval x=0)
    (eg : (G U Q T z (invB U) (1/3)).eval x=0) :
    X-C z ∣ (f6 U Q T).eval (C x) ∧ X-C z ∣ (g4 U Q T).eval (C x) := by
  have q : evalRingHom z ((g4 U Q T).eval (C x))=0 := by
    rw [g4,G,Centered.map_evalG]
    simp only [coe_evalRingHom,a,b,c,d,e,h,H,s,v,eval_C,eval_X,eval_mul,eval_neg,eval_sub,
      eval_add,eval_pow,eval_ofNat,eval_one]
    exact eg
  refine ⟨dvd_iff_isRoot.mpr ?_,dvd_iff_isRoot.mpr q⟩
  change evalRingHom z ((f6 U Q T).eval (C x))=0
  unfold f6 Centered.red
  rw [eval_sub,eval_mul,eval_mul,map_sub,map_mul,map_mul]
  change _ - _ * evalRingHom z ((g4 U Q T).eval (C x)) = 0
  rw [q,mul_zero,sub_zero,Centered.map_evalF]
  simp only [slope,zlin,zbase,dbase,coe_evalRingHom,a,b,c,d,H,s,v,eval_C,eval_X,eval_mul,
    eval_neg,eval_sub,eval_add,eval_pow,eval_ofNat,eval_one]
  exact mul_eq_zero_of_right _ ef

theorem node_property {r a' b' c' d' y : ℝ} (hu : 2 < r+a') (hp : pair r a' b' c' d' z y) :
    let u := r+a'
    let q := c'*d'-b'*(c'+d')
    let t := b'*c'*d'
    let x := node u q t z y
    x ≠ 0 ∧ X-C z ∣ (f6 u q t).eval (C x) ∧ X-C z ∣ (g4 u q t).eval (C x) := by
  let u := r+a'
  let q := c'*d'-b'*(c'+d')
  let t := b'*c'*d'
  let x := node u q t z y
  have hz := hp.1
  have eq := back u q t z hu hz y
  have ee := transform u q t z (invB u) x (invB_eq u hu)
  dsimp only at ee
  change H u q t z (invB u)+v z (invB u)*x=y at eq
  rw [eq,Weighted.fiberF,Weighted.fiberG] at ee
  obtain ⟨ef,eg⟩ := Fiber.at_pair r a' b' c' d' z y hp
  have hs : 0 < s z := by unfold s; linarith only [hz]
  have f : (F u q t z (invB u) (1/3)).eval x=0 := by
    have e := ee.1
    rw [ef,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ hs.ne')
  have g : (G u q t z (invB u) (1/3)).eval x=0 := by
    have e := ee.2
    rw [eg] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ hs.ne')
  refine ⟨?_,specialized u q t z x f g⟩
  have ne := (basic u q t z (invB u) x (invB_eq u hu)).1
  rw [eq] at ne
  intro hx
  change x=0 at hx
  have hb := hp.2.2.2.2.2.2.1
  change 0 < (6*z-2)*(z^2-z)+(-z^2+2*z+2*(u*(u-1)-q-y)-3*((u-1)*y-u*q-t)) at hb
  unfold Weighted.n Weighted.K Weighted.J s at ne
  rw [hx] at ne
  linarith only [hb,ne]

theorem retained (hu : 2 < U) (hz : 1/2 < z) {k : ℕ}
    (dv : (pc U Q T)^2*(3*X-1)*(X-C z)^k ∣ R67 U Q T) :
    k ≤ (R45 U Q T).rootMultiplicity z := by
  let v := pc U Q T^2*(3*X-1)
  have nt : (3*X-1 : ℝ[X]) ≠ 0 := by
    intro e
    have h := congrArg (eval 0) e
    norm_num at h
  have nv : v ≠ 0 := mul_ne_zero (pow_ne_zero 2 (nonzero_pc U Q T hu)) nt
  have nc : R45 U Q T ≠ 0 := fun e => by have h := degree45 U Q T hu; simp [e] at h
  have na := pow_ne_zero 3 (nonzero_slope U hu)
  have nonroot : ¬IsRoot (slope U^3) z := by
    change eval z (_^3) ≠ 0
    rw [eval_pow]
    apply pow_ne_zero
    simp only [slope,a,eval_mul,eval_add,eval_sub,eval_C,eval_one,eval_ofNat,eval_X]
    exact mul_ne_zero (by linarith) (positive_inv U hu).ne'
  have cancel : (X-C z)^k ∣ slope U^3*R45 U Q T := by
    rw [exact_quotient U Q T hu,divisor,mul_assoc (pc U Q T^2*(3*X-1))] at dv
    exact (mul_dvd_mul_iff_left nv).mp dv
  have lower := (le_rootMultiplicity_iff (mul_ne_zero na nc)).2 cancel
  rwa [rootMultiplicity_mul (mul_ne_zero na nc),rootMultiplicity_eq_zero nonroot,zero_add] at lower
end
end Persistent.Change
