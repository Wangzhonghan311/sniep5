module
public import Persistent.PathCases

public section
namespace Persistent
open Matrix Sniep5
set_option maxHeartbeats 1800000
theorem exclude_path {a b c d e f h p q l x y m z w n : ℝ} {lam : Spec5}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hf : 0 ≤ f) (hh : 0 ≤ h) (hp : 0 < p) (hpq : p ≤ q)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hm : 0 ≤ m)
    (comm : stdH a b h c d e p q f * hCertificate l x y m z w n =
      hCertificate l x y m z w n * stdH a b h c d e p q f)
    (sp : HasSpectrum5 (stdH a b h c d e p q f) lam) (ho : IsOrdered5 lam) :
    lam 2 ≤ p+q+f := by
  by_contra! ht
  have hq := hp.trans_le hpq
  have hi := (stdH_edge_bounds hp hq hf sp ho ht).2
  rw [add_sub_cancel_right] at hi
  have E := hEquations_of_commute comm
  let u := a^2/p
  let v := e^2/q
  let L := (p+q+f)*(a^2+e^2)+2*a*e*h
  have eu : a^2=p*u := (mul_div_cancel₀ _ hp.ne').symm
  have ev : e^2=q*v := (mul_div_cancel₀ _ hq.ne').symm
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hP : c*z=(u+f-p)*y := by
    have h1 := E.e01
    have h2 := E.e12
    apply mul_left_cancel₀ hp.ne'
    linear_combination p*h2 - a*h1 + y*eu
  have hQ : c*y=(v+f-q)*z := by
    have h1 := E.e34
    have h2 := E.e23
    apply mul_left_cancel₀ hq.ne'
    linear_combination -q*h2 + e*h1 + z*ev
  have hP0 : 0 < u+f-p := pos_of_mul_pos_left (hP ▸ mul_pos hc hz) hy.le
  have hQ0 : 0 < v+f-q := pos_of_mul_pos_left (hQ ▸ mul_pos hc hy) hz.le
  obtain ⟨hcb,hcd⟩ := path_cost E ha hb hd he hp hq hy hz hm eu ev hP hQ
  have hl : q*b^2+p*d^2+p^2*u+q^2*v ≤ L := by
    unfold L
    rw [eu,ev]
    linarith only [hcb,hcd,show 0 ≤ q*u*(v+f-q) by positivity,
      show 0 ≤ p*v*(u+f-p) by positivity,show 0 ≤ f*(p*u+q*v) by positivity]
  have hl' : q*b^2+p*d^2 ≤ L := by
    linarith only [hl,show 0 ≤ p^2*u by positivity,show 0 ≤ q^2*v by positivity]
  have cross : 2*c*y*z=(u+f-p)*y^2+(v+f-q)*z^2 := by
    linear_combination y*hP+z*hQ
  have try1 : 0 ≤ 2*f*(y^2+z^2)+(q-p)*(y^2-z^2) → False := by
    intro h
    apply ht.not_ge
    apply compressed_path (t:=z) hp hq hf hh ha he hy sp ho
    apply first_bound _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq eu ev hl'
    linarith only [cross,h]
  by_cases hδ : q-p ≤ 2*f
  · apply try1
    nlinarith only [mul_nonneg (show 0 ≤ 2*f+(q-p) by linarith) (sq_nonneg y),
      mul_nonneg (sub_nonneg.mpr hδ) (sq_nonneg z)]
  by_cases hzy : z ≤ y
  · apply try1
    exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hpq) (by nlinarith))
  by_cases huv : u ≤ v
  · apply ht.not_ge
    apply compressed_path (t:=y) hp hq hf hh ha he hz sp ho
    apply first_bound _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq eu ev hl'
    linarith only [cross,show 0 ≤ 2*f*(y^2+z^2) by positivity,
      mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ z^2-y^2 by nlinarith)]
  have hlt : p < q := by linarith
  have hcost := last_cost E (mul_pos ha he) eu ev hp hlt hf hv (lt_of_not_ge huv)
    (lt_of_not_ge hδ) hd hx hy hQ0 hP hQ
  have hH : a*e*h < p*u*v := by
    apply lt_of_mul_lt_mul_right _ hq.le
    calc
      _ = a*e*(h*q) := by ring
      _ < a*e*(a*e) := mul_lt_mul_of_pos_left hcost (by positivity)
      _ = _ := by rw [← sq,mul_pow,eu,ev]; ring
  have hc2 : c^2=(u+f-p)*(v+f-q) := by
    apply mul_right_cancel₀ hy.ne'
    linear_combination (v+f-q)*hP+c*hQ
  have hlast := repaired_path p q f a b c d e u v L hp hlt hf eu ev hc2 hi
    (by linarith only [hH,hcd]) hl
  apply ht.not_ge
  apply compressed_path (t:=c/(v+f-p)) hp hq hf hh ha he zero_lt_one sp ho
  simpa only [one_pow,mul_one] using hlast
end Persistent
