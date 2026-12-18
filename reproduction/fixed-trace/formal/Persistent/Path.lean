module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
namespace Persistent

theorem interlace_gap (p q f v : ℝ) (hp : 0 < p) (hq : 0 < q) (hf : 0 ≤ f)
    (h : (p+q+f)*(p+q) < q*v) : p < v+f-q := by
  apply lt_of_mul_lt_mul_left _ hq.le
  nlinarith [mul_nonneg hp.le hf, mul_nonneg hq.le hf, mul_pos hp hq]

set_option maxHeartbeats 800000 in
theorem repaired_path (p q f a b c d e u v L : ℝ)
    (hp : 0 < p) (hq : p < q) (hf : 0 ≤ f)
    (ha : a^2 = p*u) (he : e^2 = q*v)
    (hc : c^2 = (u+f-p)*(v+f-q)) (hi : (p+q+f)*(p+q) < e^2)
    (hd : p*d^2 < p*v*(p+q-f))
    (hl : q*b^2+p*d^2+p^2*u+q^2*v ≤ L) :
    let t := c/(v+f-p)
    (e*b*t+a*d)^2 ≤ L*((q+f)+(p+f)*t^2+2*c*t) := by
  have hq0 := hp.trans hq
  have hu : 0 ≤ u := nonneg_of_mul_nonneg_right (ha ▸ sq_nonneg a : 0 ≤ p*u) hp
  have hv : 0 < v := pos_of_mul_pos_right (he ▸ (lt_trans (by positivity) hi) : 0 < q*v) hq0.le
  have hi' := interlace_gap p q f v hp hq0 hf (he ▸ hi)
  let Q := v+f-q
  let W := v+f-p
  have hQ : p < Q := hi'
  have hQ0 := hp.trans hQ
  have hW : 0 < W := by dsimp [W]; linarith
  let β := p*W/Q
  have hb : 0 < β := by unfold β; positivity
  let t := c/W
  change (e*b*t+a*d)^2 ≤ L*((q+f)+(p+f)*t^2+2*c*t)
  have hbq : β*Q=p*W := div_mul_cancel₀ _ hQ0.ne'
  have hcost : q*b^2+β*d^2 ≤ L := by
    have h1 : (β-p)*d^2 < q^2*v := by
      apply lt_of_mul_lt_mul_left _ hQ0.le
      calc
        Q*((β-p)*d^2) = (q-p)*(p*d^2) := by
          unfold W Q at *
          linear_combination d^2 * hbq
        _ < (q-p)*(p*v*(p+q-f)) := mul_lt_mul_of_pos_left hd (by linarith)
        _ ≤ (q-p)*(p*v*(p+q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by linarith)
        _ = p*(q^2*v)-p^3*v := by ring
        _ ≤ Q*(q^2*v) := by nlinarith [mul_nonneg (sub_nonneg.mpr hQ.le) (show 0 ≤ q^2*v by positivity),show 0 ≤ p^3*v by positivity]
    linarith [show 0 ≤ p^2*u by positivity]
  have ht : t*W=c := div_mul_cancel₀ _ hW.ne'
  have hβ : a^2/β*W=u*Q := by
    apply (mul_right_cancel₀ hb.ne')
    rw [mul_right_comm,div_mul_cancel₀ _ hb.ne',ha]
    linear_combination -u * hbq
  have hgain : v*t^2+a^2/β ≤ (q+f)+(p+f)*t^2+2*c*t := by
    apply le_of_mul_le_mul_right _ hW
    have id : ((q+f)+(p+f)*t^2+2*c*t)*W - (v*t^2+a^2/β)*W =
        (q-p+2*f)*Q+(q+f)*(q-p)+2*f*t^2*W := by
      have htc : c*t*W=c^2 := by rw [mul_assoc,ht,sq]
      have htw : t^2*W^2=c^2 := by rw [← mul_pow,ht]
      unfold W Q at *
      linear_combination 2 * htc - htw + hc - hβ
    have hnn : 0 ≤ (q-p+2*f)*Q+(q+f)*(q-p)+2*f*t^2*W := by
      have : 0 < q-p := sub_pos.mpr hq
      positivity
    linarith only [hnn,id]
  calc
    _ ≤ (q*b^2+β*d^2)*(v*t^2+a^2/β) := by
      apply le_of_mul_le_mul_right _ (mul_pos hq0 hb)
      have eq : (a^2/β)*β=a^2 := div_mul_cancel₀ _ hb.ne'
      have hs := sq_nonneg (q*b*a-β*d*e*t)
      linear_combination hs + β*q*b^2*t^2 * he +
        β^2*d^2*t^2 * he - (q*b^2+β*d^2)*q * eq
    _ ≤ _ := mul_le_mul hcost hgain (by positivity) (le_trans (by positivity) hcost)

end Persistent
