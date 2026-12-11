module

public import Sniep5.HPatternExclusion
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

@[expose] public section

namespace Sniep5

open Matrix
local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ

namespace LoewyMcDonald

theorem diag_le_trace {A : Mat} (hn : ∀ i j, 0 ≤ A i j) (i : Fin 5) :
    A i i ≤ A.trace :=
  Finset.single_le_sum (f := fun j => A j j) (fun j _ => hn j j) (Finset.mem_univ i)

/-- In odd order five an even derangement is a five-cycle. Number its vertices
so the permutation acts by adding two, leaving the other pentagon for the certificate. -/
private theorem orbit_order : ∀ π : Equiv.Perm (Fin 5), Equiv.Perm.sign π = 1 →
    (∀ i, π i ≠ i) → Function.Bijective (fun i : Fin 5 => (π ^ (3 * i.val)) 0) ∧
      (∀ i : Fin 5, π ((π ^ (3 * i.val)) 0) = (π ^ (3 * (i+2).val)) 0) := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 5000000 in
    decide +kernel

private theorem cycle_induction {P : Fin 5 → Prop} (step : ∀ j, P j → P (j+2))
    (seed : ∃ j, P j) : ∀ j, P j := by
  classical
  have reach : ∀ (p : Fin 5 → Bool), (∀ j, p j = true → p (j+2) = true) →
      (∃ j, p j = true) → ∀ j, p j = true := by decide
  simpa using reach (fun j => decide (P j)) (by simpa using step) (by simpa using seed)

private theorem hollow_nonneg {A : Mat} (hA : IsSymmNonneg5 A) :
    IsSymmNonneg5 (A - diagonal A.diag) := by
  refine ⟨hA.1.sub (isSymm_diagonal _), fun i j => ?_⟩
  by_cases h : i = j
  · subst j; simp [diag]
  · simpa [diagonal_apply_ne _ h] using hA.2 i j

/-- Removing the diagonal leaves three strictly positive and two strictly negative eigenvalues. -/
theorem hollow_det_pos {A : Mat} {lam : Spec5} (hA : IsSymmNonneg5 A)
    (hs : HasSpectrum5 A lam) (ho : IsOrdered5 lam) (ht : A.trace < lam 2) :
    0 < (A - diagonal A.diag).det := by
  let B := A - diagonal A.diag
  have hB : IsSymmNonneg5 B := hollow_nonneg hA
  have hd (i : Fin 5) : B i i = 0 := by simp [B, diag]
  obtain ⟨μ, hom, hm, hdet⟩ := exists_ordered_spectrum_det B hB.1
  have hu := hm.third_le_add_diagonal hB.1 hom (D := A.diag) (s := A.trace)
    (by simpa [B] using hs : HasSpectrum5 (B + diagonal A.diag) lam)
    ho (fun i => diag_le_trace (A := A) hA.2 i)
  have hthird : 0 < μ 2 := by linarith
  have htrace := hm.trace_eq
  rw [trace, show B.diag = 0 from funext hd] at htrace
  simp [trace5_eq] at htrace
  have hper := (RealizableSpec5.perron ⟨B, hB, hm⟩ hom).2
  have hfour : μ 3 < 0 := by linarith [hom.2.1]
  have hpos : 0 < B.det := by
    rw [hdet, Fin.prod_univ_five]
    have := mul_pos_of_neg_of_neg hfour (hom.2.2.2.trans_lt hfour)
    have := mul_pos (hthird.trans_le (hom.2.1.trans hom.1)) (hthird.trans_le hom.2.1)
    nlinarith only [mul_pos (mul_pos this hthird) ‹0 < μ 3 * μ 4›]
  exact hpos

/-- A positive determinant term supplies a spanning cycle. -/
theorem positive_five_cycle {A : Mat} {lam : Spec5} (hA : IsSymmNonneg5 A)
    (hs : HasSpectrum5 A lam) (ho : IsOrdered5 lam) (ht : A.trace < lam 2) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i, 0 < A (σ i) (σ (i+2)) := by
  let B := A - diagonal A.diag
  have hB : IsSymmNonneg5 B := hollow_nonneg hA
  have hd (i : Fin 5) : B i i = 0 := by simp [B, diag]
  have hpos : 0 < B.det := hollow_det_pos hA hs ho ht
  rw [Matrix.det_apply] at hpos
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 5), 0 < Equiv.Perm.sign π • ∏ i, B (π i) i := by
    by_contra! hn
    exact hpos.not_ge (Finset.sum_nonpos fun π _ => hn π)
  have hsgn : Equiv.Perm.sign π = 1 := (Int.units_eq_one_or _).resolve_right (by
    intro h
    simp [h] at hπ
    exact (Finset.prod_nonneg fun j _ => hB.2 (π j) j).not_gt hπ)
  simp [hsgn] at hπ
  have he (i) : 0 < B (π i) i := (hB.2 _ _).lt_of_ne' fun hz =>
    hπ.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  have hn (i) : π i ≠ i := fun h => (he i).ne' (by rw [h]; exact hd i)
  obtain ⟨hb, horb⟩ := orbit_order π hsgn hn
  let σ := Equiv.ofBijective _ hb
  refine ⟨σ, fun i => ?_⟩
  have hor : π (σ i) = σ (i+2) := horb i
  have hp := he (σ i)
  change 0 < A (π (σ i)) (σ i) - diagonal A.diag (π (σ i)) (σ i) at hp
  rw [diagonal_apply_ne _ (hn (σ i)), sub_zero, hor, hA.1.apply] at hp
  exact hp

/-- Irreducibility, in mathlib's positive-path sense, follows already from the
strict third-eigenvalue inequality before imposing extremality. -/
theorem irreducible_of_third_gt_trace {A : Mat} {lam : Spec5} (hA : IsSymmNonneg5 A)
    (hs : HasSpectrum5 A lam) (ho : IsOrdered5 lam) (ht : A.trace < lam 2) :
    A.IsIrreducible := by
  obtain ⟨σ,hσ⟩ := positive_five_cycle hA hs ho ht
  let := A.toQuiver
  refine ⟨hA.2,fun i j => ?_⟩
  let P (v : Fin 5) := ∃ p : Quiver.Path i (σ v), 0 < p.length
  have step (v : Fin 5) (h : P v) : P (v+2) := by
    obtain ⟨p,_⟩ := h
    exact ⟨p.cons (PLift.up (hσ v)), by simp⟩
  have seed : ∃ v, P v := by
    obtain ⟨v,rfl⟩ := σ.surjective i
    exact ⟨v+2,Quiver.Path.nil.cons (PLift.up (hσ v)),by simp⟩
  obtain ⟨v,rfl⟩ := σ.surjective j
  exact cycle_induction step seed v

/-- This includes both four-plus-one and three-plus-two block decompositions. -/
theorem third_le_trace_of_reducible {A : Mat} {lam : Spec5} (hA : IsSymmNonneg5 A)
    (hs : HasSpectrum5 A lam) (ho : IsOrdered5 lam) (hr : ¬ A.IsIrreducible) :
    lam 2 ≤ A.trace :=
  le_of_not_gt fun h => hr (irreducible_of_third_gt_trace hA hs ho h)

/-- Coordinates in which the five strictly positive entries join i to i+2.
Both matrices use the same vertex ordering. -/
structure Frame (lam : Spec5) where
  A : Mat
  Y : Mat
  nonneg : IsSymmNonneg5 A
  cert : IsSymmNonneg5 Y
  nonzero : Y ≠ 0
  commute : A * Y = Y * A
  disjoint : ∀ i j, A i j * Y i j = 0
  cycle : ∀ i, 0 < A i (i+2)
  spec : HasSpectrum5 A lam

namespace Frame

variable {lam : Spec5} (F : Frame lam)

theorem chord_zero (i : Fin 5) : F.Y i (i+2) = 0 :=
  (mul_eq_zero.mp (F.disjoint i (i+2))).resolve_left (F.cycle i).ne'

theorem vanishes {i j : Fin 5} (h : 0 < F.Y i j) : F.A i j = 0 :=
  (mul_eq_zero.mp (F.disjoint i j)).resolve_right h.ne'

/-- The column of the certificate has at most its diagonal and its two neighbors. -/
theorem mul_column (i j : Fin 5) :
    (F.A * F.Y) i j = F.A i j * F.Y j j +
      F.A i (j-1) * F.Y (j-1) j + F.A i (j+1) * F.Y j (j+1) := by
  have h := F.chord_zero
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  norm_num at h0 h1 h2 h3 h4
  have sy := F.cert.1.apply
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five] <;>
    simp [show (-1 : Fin 5) = 4 from rfl, sy 0 1, sy 0 2, sy 1 3, sy 2 4, sy 3 0, sy 4 1, sy 1 2, sy 2 3, sy 3 4,
      sy 4 0, h0,h1,h2,h3,h4] <;> ring

theorem entry (i j : Fin 5) :
    F.A i j * F.Y j j + F.A i (j-1) * F.Y (j-1) j + F.A i (j+1) * F.Y j (j+1) =
    F.A j i * F.Y i i + F.A j (i-1) * F.Y (i-1) i + F.A j (i+1) * F.Y i (i+1) := by
  rw [← F.mul_column, ← F.mul_column]
  have symm : (F.A * F.Y).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, F.cert.1.eq, F.nonneg.1.eq, F.commute]
  exact symm.apply j i

theorem row_pos (i : Fin 5) : ∃ j, 0 < F.Y i j := by
  classical
  let E (i : Fin 5) := ∀ j, F.Y i j = 0
  have step {i : Fin 5} (hz : E i) : E (i+2) := by
    intro j
    change ∀ j, F.Y i j = 0 at hz
    have eq := congrArg (fun M : Mat => M i j) F.commute
    change (∑ k, F.A i k * F.Y k j) = ∑ k, F.Y i k * F.A k j at eq
    simp [hz] at eq
    have h := Finset.single_le_sum (f := fun k => F.A i k * F.Y k j)
      (fun k _ => mul_nonneg (F.nonneg.2 _ _) (F.cert.2 _ _)) (Finset.mem_univ (i+2))
    rw [eq] at h
    exact le_antisymm (le_of_not_gt fun hp => (mul_pos (F.cycle i) hp).not_ge h) (F.cert.2 _ _)
  by_contra! hn
  have hi : E i := fun j => le_antisymm (hn j) (F.cert.2 _ _)
  have allRows := cycle_induction (fun j => @step j) ⟨i,hi⟩
  exact F.nonzero (Matrix.ext fun j k => allRows j k)

def reindex (e : Equiv.Perm (Fin 5)) (hc : ∀ i, 0 < F.A (e i) (e (i+2))) : Frame lam where
  A := F.A.submatrix e e
  Y := F.Y.submatrix e e
  nonneg := ⟨F.nonneg.1.submatrix _, fun _ _ => F.nonneg.2 _ _⟩
  cert := ⟨F.cert.1.submatrix _, fun _ _ => F.cert.2 _ _⟩
  nonzero := by
    intro h
    apply F.nonzero
    ext i j
    exact congrArg (fun M : Mat => M (e.symm i) (e.symm j)) h
      |> (by simpa [Matrix.submatrix_apply] using ·)
  commute := by rw [submatrix_mul_equiv, submatrix_mul_equiv, F.commute]
  disjoint := fun _ _ => F.disjoint _ _
  cycle := hc
  spec := (charpoly_submatrix_equiv F.A _).trans F.spec

end Frame

end LoewyMcDonald
end Sniep5
