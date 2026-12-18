module
public import Persistent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

public section
namespace Persistent
open Set

private theorem twoRoots (g : ℝ → ℝ) (k : ℝ) (hk : k ≠ 0)
    (h : ∀ x y z, g x * (y-z) + g y * (z-x) + g z * (x-y) =
      k * (x-y) * (x-z) * (y-z)) :
    {x | g x = 0}.Finite ∧ {x | g x = 0}.ncard ≤ 2 := by
  classical
  by_cases ex : ∃ x, g x = 0
  · obtain ⟨x,hx⟩ := ex
    by_cases ey : ∃ y, g y = 0 ∧ x ≠ y
    · obtain ⟨y,hy,hxy⟩ := ey
      have sub : {x | g x = 0} ⊆ ({x,y} : Set ℝ) := by
        intro z hz
        change g z = 0 at hz
        by_contra hn
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
        have e := h x y z
        rw [hx,hy,hz,zero_mul,zero_mul,zero_mul,zero_add,zero_add] at e
        exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hk (sub_ne_zero.mpr hxy))
          (sub_ne_zero.mpr (Ne.symm hn.1))) (sub_ne_zero.mpr (Ne.symm hn.2))) e.symm
      exact ⟨(finite_singleton y |>.insert x).subset sub,
        (ncard_le_ncard sub (by simp)).trans (by simp [hxy])⟩
    · have sub : {x | g x = 0} ⊆ ({x} : Set ℝ) :=
        fun z hz => mem_singleton_iff.mpr (by by_contra hn; exact ey ⟨z,hz,Ne.symm hn⟩)
      exact ⟨(finite_singleton x).subset sub,(ncard_le_ncard sub (by simp)).trans (by simp)⟩
  · have e : {x | g x = 0} = ∅ := eq_empty_of_forall_notMem fun x hx => ex ⟨x,hx⟩
    simp [e]

set_option maxHeartbeats 2000000 in
theorem one_assignment (U b c d : ℝ) (h : 2 < U) (e : U = c+d-b+1) (i : Assignment) :
    {R | eq14 U b c d i R = 0}.Finite ∧ {R | eq14 U b c d i R = 0}.ncard ≤ 2 := by
  rcases i with ⟨f,s,t⟩
  apply twoRoots _ (if s then -U else -(U-1+(if f then 0 else 1/2)))
  · split_ifs <;> linarith
  · intro x y z
    subst U
    cases f <;> cases s <;> cases t <;> simp [eq14] <;> ring

theorem reflection16 (U b c d : ℝ) (h : 2 < U) (e : U = c+d-b+1) :
    (candidates U b c d).Finite ∧ (candidates U b c d).ncard ≤ 16 := by
  let S := fun i => {R | eq14 U b c d i R = 0}
  have ee : candidates U b c d = ⋃ i, S i := by ext x; simp [candidates,S]
  rw [ee]
  refine ⟨finite_iUnion (fun i => (one_assignment U b c d h e i).1), ?_⟩
  calc
    _ ≤ ∑ i, (S i).ncard := ncard_iUnion_le_of_fintype S
    _ ≤ ∑ _i : Assignment, (2 : ℕ) :=
      Finset.sum_le_sum fun i _ => (one_assignment U b c d h e i).2
    _ = 16 := by simp [Assignment]

end Persistent
