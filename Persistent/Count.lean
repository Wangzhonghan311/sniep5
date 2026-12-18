module
public import Persistent.Collision
public import Persistent.Reflection
public section
namespace Persistent
open Polynomial Change
variable (r a b c d : ℝ) (hu : 2 < r+a)
include hu
theorem fiber_multiplicity (z : ℝ) (J : Finset ℝ) (allj : ∀ j ∈ J, pair r a b c d z j) :
    J.card ≤ (R45 (r+a) (c*d-b*(c+d)) (b*c*d)).rootMultiplicity z := by
  classical
  rcases J.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · simp
  have hz := (allj y hy).1
  let U := r+a
  let Q := c*d-b*(c+d)
  let T := b*c*d
  have nf := Fiber.fiber_ne_zero U Q T z hu hz
  have hj : J.card ≤ 7 := by
    apply le_trans _ (Fiber.degF U Q T z)
    exact card_le_degree_of_subset_roots (fun j h => (mem_roots nf).mpr
      (Fiber.at_pair r a b c d z j (allj j h)).1)
  let list := J.equivFin.symm
  let x (i : Fin J.card) := node U Q T z (list i)
  have prop (i : Fin J.card) := node_property z hu (allj _ (list i).2)
  have inj : Function.Injective x := fun _ _ e =>
    list.injective (Subtype.ext (node_injective U Q T z hu hz e))
  have dvd := Centered.simultaneous_nodes hj x inj (fun i => (prop i).1)
    (X-C z) (pc U Q T) (3*X-1) (nonzero_pc U Q T hu) (f6 U Q T) (g4 U Q T)
    (Centered.red_deg ..) (Centered.degG ..) (Centered.low ..)
    (fun i => (prop i).2.1) (fun i => (prop i).2.2)
  exact retained U Q T z hu hz dvd

-- Sum the new multiplicity bound using the finite-set argument of ProjectionBound, a44fc8d.
theorem pair45 :
    {x : ℝ × ℝ | pair r a b c d x.1 x.2}.Finite ∧
    {x : ℝ × ℝ | pair r a b c d x.1 x.2}.ncard ≤ 45 := by
  classical
  let A := {p : ℝ × ℝ | pair r a b c d p.1 p.2}
  have bound (L : Finset (ℝ × ℝ)) (sub : (L : Set _) ⊆ A) : L.card ≤ 45 := by
    let p := R45 (r+a) (c*d-b*(c+d)) (b*c*d)
    let U := L.image Prod.fst ∪ p.roots.toFinset
    have counts : L.card = ∑ u ∈ U, (L.filter (fun x => x.1 = u)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ hx => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
    rw [counts]
    calc
      _ ≤ ∑ u ∈ U, p.roots.count u := by
        apply Finset.sum_le_sum
        intro u _
        let fiber := L.filter (fun x => x.1=u)
        have inj : Set.InjOn Prod.snd (fiber : Set (ℝ × ℝ)) := by
          intro x hx y hy eq
          exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) eq
        have hj : ∀ j ∈ fiber.image Prod.snd, pair r a b c d u j := by
          rintro j hj
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
          rw [← (Finset.mem_filter.mp hx).2]
          exact sub (Finset.mem_filter.mp hx).1
        rw [count_roots]
        simpa [Finset.card_image_of_injOn inj] using fiber_multiplicity r a b c d hu u _ hj
      _ = p.roots.card := Multiset.sum_count_eq_card (fun _ ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
      _ ≤ p.natDegree := card_roots' _
      _ = 45 := degree45 _ _ _ hu
  have hf : A.Finite := by
    by_contra h
    obtain ⟨L,sub,card⟩ := Set.Infinite.exists_subset_card_eq h 46
    have := bound L sub
    omega
  exact ⟨hf,by rw [Set.ncard_eq_toFinset_card _ hf]; exact bound hf.toFinset (by simp)⟩
end Persistent
