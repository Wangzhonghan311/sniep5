module
public import Persistent.Compression

public section
namespace Persistent
open Sniep5 Matrix
set_option maxHeartbeats 1500000

theorem first_bound (a b c d e f p q u v L s t : ℝ)
    (hp : 0 < p) (hq : 0 < q) (ha : a^2=p*u) (he : e^2=q*v)
    (hl : q*b^2+p*d^2 ≤ L)
    (h : u*s^2+v*t^2 ≤ (q+f)*s^2+(p+f)*t^2+2*c*s*t) :
    (e*b*t+a*d*s)^2 ≤ L*((q+f)*s^2+(p+f)*t^2+2*c*s*t) := by
  have hu : 0 ≤ u := nonneg_of_mul_nonneg_right (ha ▸ sq_nonneg a : 0 ≤ p*u) hp
  have hv : 0 ≤ v := nonneg_of_mul_nonneg_right (he ▸ sq_nonneg e : 0 ≤ q*v) hq
  apply le_trans _ (mul_le_mul hl h (by positivity) (le_trans (by positivity) hl))
  apply le_of_mul_le_mul_right _ (mul_pos hp hq)
  have hpos := sq_nonneg (q*b*a*s-p*d*e*t)
  linear_combination hpos + (q*b^2+p*d^2)*q*s^2*ha + (q*b^2+p*d^2)*p*t^2*he

theorem last_cost {a b c d e f h p q l x y m z w n u v : ℝ}
    (E : HEquations a b h c d e p q f l x y m z w n)
    (hae : 0 < a*e) (ha : a^2=p*u) (he : e^2=q*v) (hp : 0 < p) (hq : p < q) (_hf : 0 ≤ f)
    (hv : 0 < v) (huv : v < u) (hδ : 2*f < q-p) (hd : 0 < d)
    (hx : 0 < x) (hy : 0 < y) (hQ0 : 0 < v+f-q)
    (hP : c*z=(u+f-p)*y) (hQ : c*y=(v+f-q)*z) :
    h*q < a*e := by
  have E1 := E.e01
  have E2 := E.e02
  have E4 := E.e04
  have E5 := E.e13
  have E6 := E.e24
  have E7 := E.e34
  have hq0 := hp.trans hq
  have hu := hv.trans huv
  have sx : p*x^2=u*y^2 := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination -(p*x+a*y)*E1 + y^2*ha
  have sw : q*w^2=v*z^2 := by
    apply mul_left_cancel₀ hq0.ne'
    linear_combination (q*w+e*z)*E7 + z^2*he
  have cr : (v+f-q)*z^2=(u+f-p)*y^2 := by
    linear_combination y*hP - z*hQ
  have ratio : q*b^2*u*(v+f-q)=p*d^2*v*(u+f-p) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hy.ne')
    linear_combination -q*b^2*(v+f-q)*sx -
      p*q*(v+f-q)*(b*x+d*w)*E5 + p*d^2*(v+f-q)*sw + p*d^2*v*cr
  have hdiff : u*(v+f-q)<v*(u+f-p) := by
    nlinarith only [mul_pos (sub_pos.mpr huv) (show 0 < q-f by linarith),
      mul_pos hv (sub_pos.mpr hq)]
  have hbig : p*d^2 < q*b^2 := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hu hQ0).le
    rw [← mul_assoc,← mul_assoc,ratio]
    nlinarith only [mul_lt_mul_of_pos_left hdiff (show 0 < p*d^2 by positivity)]
  have hln : a*e*d*(l-n)=(q*b^2-p*d^2)*x := by
    linear_combination -e*d*E2-a*d*E6-b*d*E7+b*q*E5-d^2*E1
  have haux : h*(q*b^2-p*d^2)=a*e*(b^2-d^2) := by
    apply mul_right_cancel₀ hx.ne'
    linear_combination -h*hln-a*e*d*E4+a*e*b*E5
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hbig).le
  calc
    _ = a*e*(b^2-d^2)*q := by rw [← haux]; ring
    _ < _ := by nlinarith only [mul_pos hae (mul_pos (sub_pos.mpr hq) (pow_pos hd 2))]
end Persistent
