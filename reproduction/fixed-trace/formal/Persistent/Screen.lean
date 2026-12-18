module
public import Persistent.Outer
public import Persistent.Minimum
public section
namespace Persistent
open Sniep5

theorem screen (l : Spec) (ho : Ordered l) (hr : Realizable l) :
    0 ≤ l 0 + l 4 ∧ 0 ≤ ∑ i, l i ∧ l 1 + l 4 ≤ ∑ i, l i := by
  have h := (bridge _).mp hr
  have hp := (h.perron ho).2
  refine ⟨by linarith,h.trace_nonneg,?_⟩
  obtain ⟨A,ha,hs⟩ := h
  exact (mcdonald_neumann_ineq_proved A l ha hs ho).trans_eq hs.trace_eq

theorem regular_region (l : Spec) (ho : Ordered l)
    (reg : (∑ i, l i) ≤ 0 ∨ l 2 ≤ ∑ i, l i) :
    Realizable l ↔ criterion l := by
  change trace5 l ≤ 0 ∨ l 2 ≤ trace5 l at reg
  have per (hp : 0 ≤ l 0 + l 4) : PerronCondition l := by
    obtain ⟨h1,h2,h3,h4⟩ := ho
    exact ⟨by linarith,by linarith⟩
  constructor
  · intro h
    obtain ⟨hp,ht,hm⟩ := screen l ho h
    refine ⟨hp,ht,hm,?_⟩
    rcases reg with hz|hb
    · have e := le_antisymm hz ht
      exact Or.inr (Or.inl ⟨e,((spector_zero_trace_iff_proved l ho (per hp) e).mp
        ((bridge l).mp h)).2.2.2⟩)
    · exact Or.inl hb
  · rintro ⟨hp,ht,hm,h⟩
    apply (bridge l).mpr
    change l 1 + l 4 ≤ trace5 l at hm
    by_cases hb : l 2 ≤ trace5 l
    · apply outer_sufficiency ho (per hp) _ ht hb
      rw [trace5_eq] at hm
      linarith
    have e := le_antisymm (reg.resolve_right hb) ht
    apply (spector_zero_trace_iff_proved l ho (per hp) e).mpr
    refine ⟨e,per hp,by linarith,?_⟩
    rcases h with h|h|h
    · exact (hb h).elim
    · exact h.2
    · exact (e.not_gt h.1).elim

end Persistent
