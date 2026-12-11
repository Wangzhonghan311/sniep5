module

public import Sniep5.LoewyMcDonaldMatching
public import Sniep5.LoewyMcDonaldPath

/-! # The Loewy–McDonald extreme support theorem

The positive determinant of the hollow realization supplies a spanning cycle.
In the complementary pentagon the off-diagonal certificate is a union of paths,
or the whole pentagon. Components of orders three and four and the matching
case are excluded in the companion modules.
-/

@[expose] public section

namespace Sniep5

open Matrix
local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ

namespace LoewyMcDonald

private theorem unperm {A : Mat} {e : Equiv.Perm (Fin 5)} {P : Matrix (Fin 5) (Fin 5) PatternEntry}
    (h : matchesPattern (A.submatrix e e) P) : matchesPattern A P := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ.trans e, hσ⟩

private def cycleOrder : Equiv.Perm (Fin 5) where
  toFun := ![0,3,2,4,1]
  invFun := ![0,4,2,1,3]
  left_inv := by decide
  right_inv := by decide

private def houseOrder : Equiv.Perm (Fin 5) where
  toFun := ![3,0,1,2,4]
  invFun := ![1,2,3,0,4]
  left_inv := by decide
  right_inv := by decide

private theorem Frame.cycle_pattern {lam : Spec5} (F : Frame lam)
    (ht : 0 < trace5 lam) (he : IsExtremeSpectrum5 lam)
    (hz : ∀ i, F.A i (i+1) = 0) : ZeroPatternC F.A := by
  classical
  have positive : ∃ i, 0 < F.A i i := by
    by_contra! hn
    rw [← F.spec.trace_eq] at ht
    exact ht.not_ge (Finset.sum_nonpos fun i _ => hn i)
  have zero : ∃ i, F.A i i = 0 := by
    by_contra! hn
    obtain ⟨i,_,hmin⟩ := Finset.exists_min_image Finset.univ (fun j => F.A j j) Finset.univ_nonempty
    apply he.2 (F.A i i) ((F.nonneg.2 _ _).lt_of_ne' (hn i))
    refine ⟨_,⟨F.nonneg.1.sub (isSymm_one.smul _), fun j k => ?_⟩,shiftSpectrum_charpoly F.spec _⟩
    by_cases h : j = k
    · subst k; simpa using sub_nonneg.mpr (hmin j (Finset.mem_univ j))
    · simpa [Matrix.one_apply,h] using F.nonneg.2 j k
  have transition : ∀ p : Fin 5 → Bool, (∃ i, p i = true) → (∃ i, p i = false) →
      ∃ i, p i = true ∧ p (i+2) = false := by decide
  obtain ⟨k,hk,hk2⟩ := transition (fun j => decide (0 < F.A j j)) (by simpa using positive)
    (by obtain ⟨i,hi⟩ := zero; exact ⟨i,by simp [hi]⟩)
  simp only [decide_eq_true_eq,decide_eq_false_iff_not,not_lt] at hk hk2
  let e := Equiv.addRight k
  let G := F.reindex e (fun i => by simpa [e,add_right_comm] using F.cycle (i+k))
  have pos : 0 < G.A 0 0 := by simpa [G,Frame.reindex,e] using hk
  have z : G.A 2 2 = 0 := by simpa [G,Frame.reindex,e,add_comm] using le_antisymm hk2 (F.nonneg.2 _ _)
  have side (i : Fin 5) : G.A i (i+1) = 0 := by
    simpa [G, Frame.reindex,e,add_right_comm] using hz (i+k)
  apply unperm (e := e)
  change ZeroPatternC G.A
  refine ⟨cycleOrder, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> first
    | exact pos | exact z | exact G.nonneg.2 _ _
    | exact side 0 | exact side 1 | exact side 2 | exact side 3 | exact side 4
    | exact G.cycle 0 | exact G.cycle 1 | exact G.cycle 2 | exact G.cycle 3 | exact G.cycle 4
    | exact (G.nonneg.1.apply _ _).trans (side _)
    | exact G.nonneg.1.apply _ _ ▸ G.cycle 0
    | exact G.nonneg.1.apply _ _ ▸ G.cycle 1
    | exact G.nonneg.1.apply _ _ ▸ G.cycle 2
    | exact G.nonneg.1.apply _ _ ▸ G.cycle 3
    | exact G.nonneg.1.apply _ _ ▸ G.cycle 4

private theorem Frame.long_path {lam : Spec5} (F : Frame lam) (ht : 0 < trace5 lam)
    (he : IsExtremeSpectrum5 lam) (h0 : 0 < F.Y 0 1) (h1 : 0 < F.Y 1 2)
    (h2 : 0 < F.Y 2 3) (h3 : 0 < F.Y 3 4) : ZeroPatternH F.A ∨ ZeroPatternC F.A := by
  have s0 := F.vanishes h0
  have s1 := F.vanishes h1
  have s2 := F.vanishes h2
  have s3 := F.vanishes h3
  have sy := F.nonneg.1.apply
  rcases (F.nonneg.2 4 0).eq_or_lt with z | h4
  · right
    apply F.cycle_pattern ht he
    intro i
    fin_cases i <;> first | exact s0 | exact s1 | exact s2 | exact s3 | exact z.symm
  left
  have y4 := (mul_eq_zero.mp (F.disjoint 4 0)).resolve_left h4.ne'
  have e0 := F.entry 0 1
  have e4 := F.entry 4 3
  have e02 := F.entry 0 2
  have e42 := F.entry 4 2
  norm_num [sy 0 1,sy 1 2,sy 2 3,sy 3 4,sy 0 2,sy 2 4,sy 1 4,
    s0,s1,s2,s3,y4] at e0 e4 e02 e42
  simp only [show (-1 : Fin 5) = 4 from rfl,y4,mul_zero,zero_add,add_zero] at e0 e02
  have a : 0 < F.A 0 2 := F.cycle 0
  have b : 0 < F.A 0 3 := by rw [sy 3 0]; exact F.cycle 3
  have c : 0 < F.A 1 4 := by rw [sy 4 1]; exact F.cycle 4
  have d : 0 < F.A 2 4 := F.cycle 2
  have p : 0 < F.A 1 1 := pos_of_mul_pos_left (by
    linarith only [e0,mul_nonneg (F.nonneg.2 0 0) h0.le,mul_pos a h1] :
    0 < F.A 1 1 * F.Y 0 1) h0.le
  have r : 0 < F.A 3 3 := pos_of_mul_pos_left (by
    linarith only [e4,mul_nonneg (F.nonneg.2 4 4) h3.le,mul_pos d h2] :
    0 < F.A 3 3 * F.Y 3 4) h3.le
  have z0 := F.vanishes (pos_of_mul_pos_right (by
    linarith only [e02,mul_nonneg a.le (F.cert.2 2 2),mul_pos b h2] :
    0 < F.A 0 2 * F.Y 0 0) a.le)
  have z4 := F.vanishes (pos_of_mul_pos_right (by
    linarith only [e42,mul_nonneg d.le (F.cert.2 2 2),mul_pos c h1] :
    0 < F.A 2 4 * F.Y 4 4) d.le)
  refine ⟨houseOrder, fun i j => ?_⟩
  have s4 : 0 < F.A 0 4 := by rw [sy 4 0]; exact h4
  have e : 0 < F.A 1 3 := F.cycle 1
  fin_cases i <;> fin_cases j <;> first
    | exact F.nonneg.2 _ _
    | assumption
    | exact (sy _ _).trans s0 | exact (sy _ _).trans s1
    | exact (sy _ _).trans s2 | exact (sy _ _).trans s3
    | exact (sy _ _).symm ▸ a | exact (sy _ _).symm ▸ b | exact (sy _ _).symm ▸ c
    | exact (sy _ _).symm ▸ d | exact (sy _ _).symm ▸ e
private def edge (u : Fin 5 → Bool) (i j : Fin 5) : Bool :=
  (j == i+1 && u i) || (i == j+1 && u j)
private def order (k : Fin 5) (rev : Bool) : Equiv.Perm (Fin 5) :=
  if rev then (Equiv.neg _).trans (Equiv.addRight k) else Equiv.addRight k
private theorem cover : ∀ (u : Fin 5 → Bool) (v : Fin 5), (∃ j, edge u v j = true) →
    ∃ (k : Fin 5) (rev : Bool),
      let e := order k rev
      let b (i : Fin 5) := edge u (e i) (e (i+1)) = true
      (b 0 ∧ b 1 ∧ b 2 ∧ b 3) ∨
      (b 0 ∧ b 1 ∧ b 2 ∧ ¬b 3 ∧ ¬b 4) ∨
      (b 0 ∧ b 1 ∧ ¬b 2 ∧ ¬b 4) ∨
      (¬b 1 ∧ ¬b 3 ∧ ¬b 4 ∧ (e 0 = v ∨ e 1 = v)) := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 5000000 in
    decide +kernel

private theorem Frame.classify {lam : Spec5} (F : Frame lam) (hu : InU1 lam)
    (he : IsExtremeSpectrum5 lam) : ZeroPatternH F.A ∨ ZeroPatternC F.A := by
  classical
  let u (i : Fin 5) := decide (0 < F.Y i (i+1))
  have edge_iff (i j : Fin 5) (hne : i ≠ j) : edge u i j = true ↔ 0 < F.Y i j := by
    simp only [edge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,u,decide_eq_true_eq]
    constructor
    · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩)
      · exact h
      · rwa [F.cert.1.apply]
    intro h
    have cases5 : ∀ i j : Fin 5, i ≠ j → j = i+1 ∨ i = j+1 ∨ j = i+2 ∨ i = j+2 := by decide
    rcases cases5 i j hne with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl,h⟩
    · exact Or.inr ⟨rfl,by rwa [F.cert.1.apply] at h⟩
    · exact (h.ne' (F.chord_zero _)).elim
    · exact (h.ne' ((F.cert.1.apply _ _).trans (F.chord_zero _))).elim
  obtain ⟨v,hv⟩ : ∃ i, 0 < F.A i i := by
    by_contra! hn
    exact hu.2.2.2.1.not_ge (F.spec.trace_eq ▸ Finset.sum_nonpos (fun i _ => hn i))
  have q := (mul_eq_zero.mp (F.disjoint v v)).resolve_left hv.ne'
  obtain ⟨j,hj⟩ := F.row_pos v
  have hjne : v ≠ j := fun h => hj.ne' (h ▸ q)
  obtain ⟨k,rev,hcase⟩ := cover u v ⟨j,(edge_iff v j hjne).2 hj⟩
  let e := order k rev
  have preserves : ∀ (k : Fin 5) (rev : Bool) (i : Fin 5),
      order k rev (i+2) = order k rev i + 2 ∨ order k rev i = order k rev (i+2) + 2 := by decide
  let G := F.reindex e (fun i => by
    rcases preserves k rev i with hh | hh
    · exact hh.symm ▸ F.cycle (e i)
    · rw [F.nonneg.1.apply]
      exact hh.symm ▸ F.cycle (e (i+2)))
  let b (i : Fin 5) := edge u (e i) (e (i+1)) = true
  have ne5 : ∀ i : Fin 5, i ≠ i+1 := by decide
  have adj (i : Fin 5) : b i ↔ 0 < G.Y i (i+1) :=
    edge_iff (e i) (e (i+1)) (fun h => ne5 i (e.injective h))
  have zero (i : Fin 5) (h : ¬ b i) : G.Y i (i+1) = 0 :=
    le_antisymm (le_of_not_gt (h ∘ (adj i).2)) (G.cert.2 _ _)
  have ht : G.A.trace < lam 2 := G.spec.trace_eq ▸ hu.2.2.2.2
  change (b 0 ∧ b 1 ∧ b 2 ∧ b 3) ∨
      (b 0 ∧ b 1 ∧ b 2 ∧ ¬b 3 ∧ ¬b 4) ∨
      (b 0 ∧ b 1 ∧ ¬b 2 ∧ ¬b 4) ∨
      (¬b 1 ∧ ¬b 3 ∧ ¬b 4 ∧ (e 0 = v ∨ e 1 = v)) at hcase
  rcases hcase with ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3,h4⟩ | ⟨h0,h1,h2,h4⟩ | ⟨h1,h3,h4,hv'⟩
  · exact (G.long_path hu.2.2.2.1 he ((adj 0).1 h0) ((adj 1).1 h1) ((adj 2).1 h2)
      ((adj 3).1 h3)).imp (unperm (e := e)) (unperm (e := e))
  · exact (G.no_four hu.2.1 ht ((adj 0).1 h0) ((adj 1).1 h1) ((adj 2).1 h2)
      (zero 3 h3) (zero 4 h4)).elim
  · exact (G.no_three hu.2.1 ht ((adj 0).1 h0) ((adj 1).1 h1) (zero 2 h2) (zero 4 h4)).elim
  · exact (G.no_matching_at hu.2.1 ht (zero 1 h1) (zero 3 h3) (zero 4 h4)
      (by
        change 0 < F.A (e 0) (e 0) ∨ 0 < F.A (e 1) (e 1)
        rcases hv' with h | h
        · exact Or.inl (h.symm ▸ hv)
        · exact Or.inr (h.symm ▸ hv))).elim

end LoewyMcDonald

/-- The Loewy–McDonald extreme support theorem for every realization in U₁. -/
theorem loewy_mcdonald_2004_thm4_proved (A : Matrix (Fin 5) (Fin 5) ℝ) (lam : Spec5)
    (hA : IsSymmNonneg5 A) (hspec : HasSpectrum5 A lam) (hU1 : InU1 lam)
    (hextreme : IsExtremeSpectrum5 lam) :
    ZeroPatternH A ∨ ZeroPatternC A := by
  obtain ⟨σ,cycle⟩ := LoewyMcDonald.positive_five_cycle hA hspec hU1.2.1
    (hspec.trace_eq ▸ hU1.2.2.2.2)
  let B := A.submatrix σ σ
  have hB : IsSymmNonneg5 B := ⟨hA.1.submatrix _,fun _ _ => hA.2 _ _⟩
  have hs : HasSpectrum5 B lam := (charpoly_submatrix_equiv A σ).trans hspec
  obtain ⟨Y,hn,hy,hc,hd⟩ := complementary_certificate hB
    (fun hp => hp.not_extreme hB.1 hs hextreme)
  let F : LoewyMcDonald.Frame lam := ⟨B,Y,hB,hy,hn,hc,hd,cycle,hs⟩
  exact (F.classify hU1 hextreme).imp (LoewyMcDonald.unperm (e := σ)) (LoewyMcDonald.unperm (e := σ))

end Sniep5
