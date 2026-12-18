module
public import Persistent.Lift
public import Persistent.Matrix
public import Persistent.Screen
public import Persistent.ReflectMatrix
public section
namespace Persistent
open Sniep5

theorem normalized_sufficient (r a b c d : ℝ) (hu : r+a=c+d-b+1) (hb : 1 < b)
    (ha : b ≤ a) (hc : c ≤ d) (hd : d ≤ r) (hbc : -c ≤ b)
    (h : (∃ R ∈ candidates (r+a) b c d, d ≤ R ∧ R ≤ r) ∨ ∃ z H, pair r a b c d z H) :
    Realizable (along (r+a) b c d r) := by
  have step (R : ℝ) := lift (r+a) b c d r R
    (by linarith) (by linarith) hbc hc (by linarith) (by linarith)
  rcases h with ⟨R,hR,hd',hr⟩|⟨z,H,hp⟩
  · exact step R ⟨hd',hr⟩ (reflection_realizes _ _ _ _ _ hu hb hc hd' (by linarith) hR)
  · obtain ⟨R,hR,hreal⟩ := pair_realizes _ _ _ _ _ _ _ hu hd hp
    exact step R hR hreal

theorem normalized_data (l : Spec) (ho : Ordered l) (hp : 0 ≤ l 0 + l 4)
    {S : ℝ} (es : S=∑ i, l i) (hs : 0 < S) (hb : S < l 2) :
    let r := l 0/S
    let a := l 1/S
    let b := l 2/S
    let c := -l 3/S
    let d := -l 4/S
    r+a=c+d-b+1 ∧ 1 < b ∧ b ≤ a ∧ c ≤ d ∧ d ≤ r ∧ -c ≤ b ∧
    (Realizable (along (r+a) b c d r) ↔ Realizable l) := by
  obtain ⟨h1,h2,h3,h4⟩ := ho
  change S = trace5 l at es
  rw [trace5_eq] at es
  dsimp only
  refine ⟨?_,(one_lt_div hs).mpr hb,div_le_div_of_nonneg_right h2 hs.le,
    div_le_div_of_nonneg_right (neg_le_neg h4) hs.le,
    div_le_div_of_nonneg_right (by linarith) hs.le,?_,?_⟩
  · field_simp; linarith
  · rw [← neg_div,neg_neg]; exact div_le_div_of_nonneg_right h3 hs.le
  · rw [show along (l 0/S+l 1/S) (l 2/S) (-l 3/S) (-l 4/S) (l 0/S) = S⁻¹ • l by
      ext i; fin_cases i <;> simp [along,div_eq_mul_inv,mul_comm],bridge,bridge]
    constructor
    · intro h
      simpa [smul_smul,hs.ne'] using h.smul_pos hs
    · exact fun h => h.smul_pos (inv_pos.mpr hs)

theorem sufficient (l : Spec) (ho : Ordered l) (h : criterion l) : Realizable l := by
  by_cases reg : (∑ i, l i) ≤ 0 ∨ l 2 ≤ ∑ i, l i
  · exact (regular_region l ho reg).mpr h
  push Not at reg
  obtain ⟨hp,_,_,h⟩ := h
  obtain ⟨hu,hb,ha,hc,hd,hbc,he⟩ := normalized_data l ho hp rfl reg.1 reg.2
  apply he.mp
  apply normalized_sufficient _ _ _ _ _ hu hb ha hc hd hbc
  exact ((h.resolve_left reg.2.not_ge).resolve_left (fun e => reg.1.ne' e.1)).2

end Persistent
