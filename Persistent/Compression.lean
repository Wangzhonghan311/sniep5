module
import Mathlib.Algebra.Order.Star.Real
public import Sniep5.HPatternExclusion
public import Persistent.Path
public section
namespace Persistent
open Matrix Sniep5
set_option maxHeartbeats 1200000

theorem compressed_path {a b c d e f h p q s t : ℝ} {l : Spec5}
    (hp : 0 < p) (hq : 0 < q) (hf : 0 ≤ f) (hh : 0 ≤ h)
    (ha : 0 < a) (he : 0 < e) (hs : 0 < s)
    (sp : HasSpectrum5 (stdH a b h c d e p q f) l) (ho : IsOrdered5 l)
    (bound : (e*b*t+a*d*s)^2 ≤ ((p+q+f)*(a^2+e^2)+2*a*e*h)*
      ((q+f)*s^2+(p+f)*t^2+2*c*s*t)) : l 2 ≤ p+q+f := by
  by_contra! ht
  let B : Matrix (Fin 5) (Fin 3) ℝ := !![e,0,0; 0,s,0; 0,0,1; 0,-t,0; -a,0,0]
  apply lt_irrefl (l 2)
  apply sp.third_lt_of_rayleigh_lt (stdH_isSymm ..) ho B
  intro x hx
  have hv : B *ᵥ x = ![e*x 0, s*x 1, x 2, -t*x 1, -a*x 0] := by
    ext i
    fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hn : B *ᵥ x ≠ 0 := by
    rw [hv]
    intro heq
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    simp [he.ne',hs.ne'] at h0 h1 h2
    apply hx
    ext i
    fin_cases i <;> simp [h0,h1,h2]
  have hn' : 0 < (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    simpa using dotProduct_self_star_pos_iff.mpr hn
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right ht hn')
  have hquad := quadratic2_nonneg (u:=x 0) (v:=x 1) (by positivity) bound
  rw [hv]
  simp [stdH, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  linarith only [hquad, show 0 ≤ (p+q)*(x 2)^2 by positivity]

theorem path_cost {a b c d e f h p q x y z w l n k u v : ℝ}
    (E : HEquations a b h c d e p q f l x y z w k n)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hp : 0 < p) (hq : 0 < q) (hy : 0 < y) (hw : 0 < w)
    (hz : 0 ≤ z) (hu : a^2=p*u) (hv : e^2=q*v)
    (hP : c*w=(u+f-p)*y) (hQ : c*y=(v+f-q)*w) :
    q*b^2 ≤ q*u*(p-(v+f-q))+a*e*h ∧ p*d^2 ≤ p*v*(q-(u+f-p))+a*e*h := by
  have e1 := E.e01
  have e2 := E.e02
  have e3 := E.e03
  have e4 := E.e14
  have e5 := E.e24
  have e6 := E.e34
  constructor
  · apply le_of_mul_le_mul_right _ hw
    have ec : a*c*x=u*(v+f-q)*w := by
      apply mul_left_cancel₀ hp.ne'
      linear_combination -a*c*e1 + c*y*hu + p*u*hQ
    have ed : q*b^2*w + a*q*b*z = q*u*(p-(v+f-q))*w+a*e*h*w := by
      linear_combination q*b*e2 - a*q*e3 + q*w*hu + a*h*e6 - q*ec
    linarith only [ed,show 0 ≤ a*q*b*z by positivity]
  · apply le_of_mul_le_mul_right _ hy
    have ec : e*c*k=v*(u+f-p)*y := by
      apply mul_left_cancel₀ hq.ne'
      linear_combination e*c*e6 + c*w*hv + q*v*hP
    have ed : p*d^2*y + e*p*d*z = p*v*(q-(u+f-p))*y+a*e*h*y := by
      linear_combination -p*d*e5 + e*p*e4 + p*y*hv - e*h*e1 - p*ec
    linarith only [ed,show 0 ≤ e*p*d*z by positivity]
end Persistent
