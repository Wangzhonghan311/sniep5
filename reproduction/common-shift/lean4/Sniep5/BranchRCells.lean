module

public import Sniep5.BranchRSufficiency
public import Sniep5.Spectrum
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Polynomial

/-! Section 8: the reflection test is constant on at most 43 sign cells per assignment. -/

@[expose] public section

namespace Sniep5

open Polynomial Set

noncomputable section

namespace BranchR

variable (rho mu beta q k tau : ℝ)

def arPoly (mu q : ℝ) : ℝ[X] := C 2 * (X + C (q - mu))

def YPoly : ℝ[X] :=
  C (k * (rho + beta) - rho * beta - mu * q + tau * (q - mu)) +
    C (2 * (tau - (q - mu))) * X - C 4 * X ^ 2

def YPlusArPoly : ℝ[X] := YPoly rho mu beta q k tau + arPoly mu q * X

def BPoly : ℝ[X] :=
  YPoly rho mu beta q k tau + arPoly mu q * (C tau - C 4 * X - C (q - mu))

def BPlus2ArPoly : ℝ[X] := BPoly rho mu beta q k tau + C 2 * (arPoly mu q * X)

def BMinus2YPoly : ℝ[X] := BPoly rho mu beta q k tau - C 2 * YPoly rho mu beta q k tau

def CPoly : ℝ[X] :=
  -(C 2 * X + C (q - mu)) * YPoly rho mu beta q k tau -
    C (mu * q) * (C tau - C 2 * X) + C (rho * beta * k)

def UPoly : ℝ[X] := arPoly mu q * X ^ 2 + BPoly rho mu beta q k tau * X + CPoly rho mu beta q k tau

def DiscPoly : ℝ[X] := BPoly rho mu beta q k tau ^ 2 - C 4 * (arPoly mu q * CPoly rho mu beta q k tau)

@[simp] private theorem eval_arPoly (r : ℝ) : (arPoly mu q).eval r = Ar mu q r := by
  simp [arPoly, Ar]

@[simp] theorem eval_YPoly (r : ℝ) : (YPoly rho mu beta q k tau).eval r = Y rho mu beta q k tau r := by
  simp [YPoly, Y]

@[simp] theorem eval_YPlusArPoly (r : ℝ) :
    (YPlusArPoly rho mu beta q k tau).eval r = Y rho mu beta q k tau r + Ar mu q r * r := by
  simp [YPlusArPoly]

@[simp] theorem eval_BPoly (r : ℝ) :
    (BPoly rho mu beta q k tau).eval r = Y rho mu beta q k tau r + Ar mu q r * (tau - 4 * r - (q - mu)) := by
  simp [BPoly]

@[simp] theorem eval_BPlus2ArPoly (r : ℝ) :
    (BPlus2ArPoly rho mu beta q k tau).eval r =
      Y rho mu beta q k tau r + Ar mu q r * (tau - 4 * r - (q - mu)) + 2 * Ar mu q r * r := by
  simp [BPlus2ArPoly, mul_assoc]

@[simp] theorem eval_BMinus2YPoly (r : ℝ) :
    (BMinus2YPoly rho mu beta q k tau).eval r =
      Y rho mu beta q k tau r + Ar mu q r * (tau - 4 * r - (q - mu)) - 2 * Y rho mu beta q k tau r := by
  simp [BMinus2YPoly]

@[simp] theorem eval_CPoly (r : ℝ) : (CPoly rho mu beta q k tau).eval r = F rho mu beta q k tau r 0 := by
  simp only [CPoly, F, eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_YPoly]
  ring

@[simp] theorem eval_UPoly (r : ℝ) : (UPoly rho mu beta q k tau).eval r = F rho mu beta q k tau r r := by
  simp [UPoly, F, eval_CPoly, mul_assoc]

@[simp] theorem eval_DiscPoly (r : ℝ) :
    (DiscPoly rho mu beta q k tau).eval r =
      (Y rho mu beta q k tau r + Ar mu q r * (tau - 4 * r - (q - mu))) ^ 2 -
        4 * Ar mu q r * F rho mu beta q k tau r 0 := by
  simp [DiscPoly, mul_assoc]

theorem SignTest_iff_polys (r : ℝ) :
    SignTest rho mu beta q k tau r ↔
      0 ≤ r ∧ 2 * r ≤ tau ∧ 0 ≤ (YPlusArPoly rho mu beta q k tau).eval r ∧
        ((0 ≤ (YPoly rho mu beta q k tau).eval r ∧
          (0 ≤ (CPoly rho mu beta q k tau).eval r ∨ 0 ≤ (UPoly rho mu beta q k tau).eval r) ∧
          ((CPoly rho mu beta q k tau).eval r ≤ 0 ∨ (UPoly rho mu beta q k tau).eval r ≤ 0 ∨
            ((BPoly rho mu beta q k tau).eval r ≤ 0 ∧ 0 ≤ (BPlus2ArPoly rho mu beta q k tau).eval r ∧
              0 ≤ (DiscPoly rho mu beta q k tau).eval r))) ∨
         ((YPoly rho mu beta q k tau).eval r < 0 ∧
          ((UPoly rho mu beta q k tau).eval r ≤ 0 ∨
            ((BMinus2YPoly rho mu beta q k tau).eval r ≤ 0 ∧ 0 ≤ (BPlus2ArPoly rho mu beta q k tau).eval r ∧
              0 ≤ (DiscPoly rho mu beta q k tau).eval r)))) := by
  simp only [SignTest, eval_YPlusArPoly, eval_YPoly, eval_CPoly, eval_UPoly, eval_BPoly,
    eval_BPlus2ArPoly, eval_BMinus2YPoly, eval_DiscPoly]

private theorem natDegree_arPoly_le : (arPoly mu q).natDegree ≤ 1 := by
  unfold arPoly
  exact (natDegree_C_mul_le ..).trans (by simpa using natDegree_add_le (X : ℝ[X]) (C (q - mu)))

theorem natDegree_YPoly_le : (YPoly rho mu beta q k tau).natDegree ≤ 2 := by
  unfold YPoly
  refine (natDegree_sub_le_of_le (m := 2) (n := 2) ?_ ?_).trans (by decide)
  · apply natDegree_add_le_of_degree_le
    · simp only [natDegree_C, zero_le]
    · exact (natDegree_C_mul_le ..).trans (by simp)
  · exact (natDegree_C_mul_le ..).trans (by simp)

private theorem natDegree_arPoly_mul_X_le : (arPoly mu q * X).natDegree ≤ 2 :=
  natDegree_mul_le_of_le (natDegree_arPoly_le mu q) (natDegree_X_le : (X : ℝ[X]).natDegree ≤ 1)

theorem natDegree_YPlusArPoly_le : (YPlusArPoly rho mu beta q k tau).natDegree ≤ 2 :=
  natDegree_add_le_of_degree_le (natDegree_YPoly_le ..) (natDegree_arPoly_mul_X_le mu q)

theorem natDegree_BPoly_le : (BPoly rho mu beta q k tau).natDegree ≤ 2 := by
  apply natDegree_add_le_of_degree_le (natDegree_YPoly_le ..)
  apply natDegree_mul_le_of_le (natDegree_arPoly_le mu q) (n := 1)
  refine (natDegree_sub_le_of_le (m := 1) (n := 1) ?_ ?_).trans (by decide)
  · refine (natDegree_sub_le_of_le (m := 1) (n := 1) ?_ ?_).trans (by decide)
    · simp
    · exact (natDegree_C_mul_le ..).trans natDegree_X_le
  · simp

theorem natDegree_BPlus2ArPoly_le : (BPlus2ArPoly rho mu beta q k tau).natDegree ≤ 2 :=
  natDegree_add_le_of_degree_le (natDegree_BPoly_le ..)
    ((natDegree_C_mul_le ..).trans (natDegree_arPoly_mul_X_le mu q))

theorem natDegree_BMinus2YPoly_le : (BMinus2YPoly rho mu beta q k tau).natDegree ≤ 2 := by
  unfold BMinus2YPoly
  simpa only [max_self] using natDegree_sub_le_of_le (natDegree_BPoly_le ..)
    ((natDegree_C_mul_le 2 _).trans (natDegree_YPoly_le rho mu beta q k tau))

theorem natDegree_CPoly_le : (CPoly rho mu beta q k tau).natDegree ≤ 3 := by
  apply natDegree_add_le_of_degree_le _ (by simp only [natDegree_C, zero_le] : (C (rho * beta * k)).natDegree ≤ 3)
  refine (natDegree_sub_le_of_le (m := 3) (n := 3) ?_ ?_).trans (by decide)
  · apply natDegree_mul_le_of_le (m := 1) (natDegree_neg_le_of_le ?_) (natDegree_YPoly_le ..)
    exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans natDegree_X_le) (by simp)
  · apply (natDegree_C_mul_le ..).trans
    apply le_trans (natDegree_sub_le ..)
    simp only [natDegree_C, zero_le, max_eq_right]
    exact (natDegree_C_mul_le ..).trans (by simp)

theorem natDegree_UPoly_le : (UPoly rho mu beta q k tau).natDegree ≤ 3 := by
  apply natDegree_add_le_of_degree_le _ (natDegree_CPoly_le ..)
  exact natDegree_add_le_of_degree_le
    (natDegree_mul_le_of_le (natDegree_arPoly_le ..) (by simp : (X ^ 2 : ℝ[X]).natDegree ≤ 2))
    (natDegree_mul_le_of_le (natDegree_BPoly_le ..) (natDegree_X_le : (X : ℝ[X]).natDegree ≤ 1))

theorem natDegree_DiscPoly_le : (DiscPoly rho mu beta q k tau).natDegree ≤ 4 := by
  unfold DiscPoly
  simpa only [max_self] using natDegree_sub_le_of_le
    (natDegree_pow_le_of_le 2 (natDegree_BPoly_le rho mu beta q k tau))
    ((natDegree_C_mul_le 4 _).trans (natDegree_mul_le_of_le (natDegree_arPoly_le mu q)
      (natDegree_CPoly_le rho mu beta q k tau)))

/-- The eight sign polynomials in manuscript order. -/
def signPolys : List ℝ[X] :=
  [YPoly rho mu beta q k tau, YPlusArPoly rho mu beta q k tau, BPoly rho mu beta q k tau,
    BPlus2ArPoly rho mu beta q k tau, BMinus2YPoly rho mu beta q k tau, CPoly rho mu beta q k tau,
    UPoly rho mu beta q k tau, DiscPoly rho mu beta q k tau]

theorem signPolys_degree_sum_le : ((signPolys rho mu beta q k tau).map natDegree).sum ≤ 20 := by
  simp only [signPolys, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have hY := natDegree_YPoly_le rho mu beta q k tau
  have hYr := natDegree_YPlusArPoly_le rho mu beta q k tau
  have hB := natDegree_BPoly_le rho mu beta q k tau
  have hBr := natDegree_BPlus2ArPoly_le rho mu beta q k tau
  have hBy := natDegree_BMinus2YPoly_le rho mu beta q k tau
  have hC := natDegree_CPoly_le rho mu beta q k tau
  have hU := natDegree_UPoly_le rho mu beta q k tau
  have hD := natDegree_DiscPoly_le rho mu beta q k tau
  omega

/-- The distinct roots in the closed search interval. The zero polynomial contributes no roots. -/
def rootPoints (tau : ℝ) (p : ℝ[X]) : Finset ℝ := by
  classical
  exact p.roots.toFinset.filter (· ∈ Icc 0 (tau / 2))

private theorem mem_rootPoints {tau r : ℝ} {p : ℝ[X]} :
    r ∈ rootPoints tau p ↔ r ∈ Icc 0 (tau / 2) ∧ p ≠ 0 ∧ p.eval r = 0 := by
  classical
  rw [rootPoints, Finset.mem_filter, Multiset.mem_toFinset, mem_roots', IsRoot, and_comm]

private theorem rootPoints_card_le (tau : ℝ) (p : ℝ[X]) :
    (rootPoints tau p).card ≤ p.natDegree := by
  classical
  exact (Finset.card_filter_le ..).trans ((Multiset.toFinset_card_le _).trans (card_roots' p))

/-- Collect the roots from the list by finset union, counting shared roots only once. -/
def collectRoots (tau : ℝ) : List ℝ[X] → Finset ℝ
  | [] => ∅
  | p :: ps => rootPoints tau p ∪ collectRoots tau ps

private theorem mem_collectRoots {tau r : ℝ} {ps : List ℝ[X]} :
    r ∈ collectRoots tau ps ↔ ∃ p ∈ ps, r ∈ rootPoints tau p := by
  induction ps with
  | nil => simp [collectRoots]
  | cons p ps ih => simp [collectRoots, ih, List.mem_cons, or_and_right, exists_or]

private theorem collectRoots_card_le (tau : ℝ) (ps : List ℝ[X]) :
    (collectRoots tau ps).card ≤ (ps.map natDegree).sum := by
  induction ps with
  | nil => simp [collectRoots]
  | cons p ps ih =>
    exact (Finset.card_union_le ..).trans (add_le_add (rootPoints_card_le tau p) ih)

/-- Critical points from Section 8, with both endpoints inserted. -/
def critPoints : Finset ℝ :=
  insert 0 (insert (tau / 2) (collectRoots tau (signPolys rho mu beta q k tau)))

def critSet : Set ℝ := critPoints rho mu beta q k tau

theorem mem_critSet (r : ℝ) :
    r ∈ critSet rho mu beta q k tau ↔ r = 0 ∨ r = tau / 2 ∨
      r ∈ Icc 0 (tau / 2) ∧ ∃ p ∈ signPolys rho mu beta q k tau, p ≠ 0 ∧ p.eval r = 0 := by
  simp only [critSet, critPoints, Finset.mem_coe, Finset.mem_insert, mem_collectRoots, mem_rootPoints]
  constructor
  · rintro (h | h | ⟨p, hp, hr, hz⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hr, p, hp, hz⟩)
  · rintro (h | h | ⟨hr, p, hp, hz⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨p, hp, hr, hz⟩)

theorem critSet_finite : (critSet rho mu beta q k tau).Finite :=
  (critPoints rho mu beta q k tau).finite_toSet

theorem critSet_ncard_le : (critSet rho mu beta q k tau).ncard ≤ 22 := by
  rw [critSet, ncard_coe_finset]
  calc
    _ ≤ (insert (tau / 2) (collectRoots tau (signPolys rho mu beta q k tau))).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ (collectRoots tau (signPolys rho mu beta q k tau)).card + 1 + 1 :=
      Nat.add_le_add_right (Finset.card_insert_le _ _) _
    _ ≤ 22 := by
      have hroots := (collectRoots_card_le tau _).trans (signPolys_degree_sum_le rho mu beta q k tau)
      omega

private theorem critSet_subset (ht : 0 ≤ tau) : critSet rho mu beta q k tau ⊆ Icc 0 (tau / 2) := by
  intro r hr
  rcases (mem_critSet rho mu beta q k tau r).1 hr with h | h | ⟨hi, _⟩
  · subst r
    exact left_mem_Icc.2 (by positivity)
  · subst r
    exact right_mem_Icc.2 (by positivity)
  · exact hi

/-- A list partition into nonempty, pairwise disjoint cells. -/
structure CellPartition (cells : List (Set ℝ)) (domain : Set ℝ) : Prop where
  nonempty : ∀ I ∈ cells, I.Nonempty
  disjoint : cells.Pairwise Disjoint
  cover : (⋃ I ∈ cells, I) = domain

theorem CellPartition.subset {cs : List (Set ℝ)} {domain I : Set ℝ}
    (h : CellPartition cs domain) (hI : I ∈ cs) : I ⊆ domain := by
  rw [← h.cover]
  exact subset_iUnion₂ (s := fun (J : Set ℝ) (_ : J ∈ cs) => J) I hI

/-- Interleave singleton cut points with the open gaps between consecutive cut points. -/
def cellsFrom (a : ℝ) : List ℝ → List (Set ℝ)
  | [] => [{a}]
  | b :: tail => {a} :: Ioo a b :: cellsFrom b tail

private theorem cellsFrom_length (a : ℝ) (tail : List ℝ) :
    (cellsFrom a tail).length = 2 * tail.length + 1 := by
  induction tail generalizing a with
  | nil => rfl
  | cons b tail ih =>
    simp only [cellsFrom, List.length_cons, ih]
    omega

private theorem cellsFrom_spec {a hi : ℝ} {tail : List ℝ}
    (hs : (a :: tail).Pairwise (· < ·)) (hhi : hi ∈ a :: tail)
    (hub : ∀ x ∈ a :: tail, x ≤ hi) :
    CellPartition (cellsFrom a tail) (Icc a hi) ∧
      ∀ I ∈ cellsFrom a tail, (∃ x, I = {x}) ∨
        ∃ l u, I = Ioo l u ∧ ∀ x ∈ I, x ∉ a :: tail := by
  induction tail generalizing a with
  | nil =>
    have heq : hi = a := List.mem_singleton.1 hhi
    subst hi
    refine ⟨⟨?_, by simp [cellsFrom], ?_⟩, ?_⟩ <;> simp [cellsFrom]
  | cons b tail ih =>
    have hab := (List.pairwise_cons.1 hs).1 b List.mem_cons_self
    have hbhi := hub b (List.mem_cons_of_mem _ List.mem_cons_self)
    have htail : hi ∈ b :: tail := by
      rcases List.mem_cons.1 hhi with he | ht
      · exact (hab.not_ge (he ▸ hbhi)).elim
      · exact ht
    obtain ⟨hpart, hshape⟩ := ih (List.pairwise_cons.1 hs).2 htail
      (fun x hx => hub x (List.mem_cons_of_mem _ hx))
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro I hI
      rcases List.mem_cons.1 hI with rfl | hI
      · exact singleton_nonempty a
      rcases List.mem_cons.1 hI with rfl | hI
      · exact nonempty_Ioo.2 hab
      · exact hpart.nonempty I hI
    · change ({a} :: Ioo a b :: cellsFrom b tail).Pairwise Disjoint
      refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, hpart.disjoint⟩⟩
      · intro I hI
        apply Set.disjoint_left.2
        intro x hx hxI
        have he : x = a := hx
        subst x
        rcases List.mem_cons.1 hI with rfl | hI
        · exact (lt_irrefl a) hxI.1
        · exact hab.not_ge (hpart.subset hI hxI).1
      · intro I hI
        exact Set.disjoint_left.2 fun _ hx hxI => hx.2.not_ge (hpart.subset hI hxI).1
    · ext x
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨I, hI, hx⟩
        rcases List.mem_cons.1 hI with rfl | hI
        · have he : x = a := hx
          exact he.symm ▸ left_mem_Icc.2 (hab.le.trans hbhi)
        rcases List.mem_cons.1 hI with rfl | hI
        · exact ⟨hx.1.le, hx.2.le.trans hbhi⟩
        · have hxt := hpart.subset hI hx
          exact ⟨hab.le.trans hxt.1, hxt.2⟩
      · intro hx
        rcases hx.1.eq_or_lt with he | hax
        · exact ⟨{a}, List.mem_cons_self, he.symm⟩
        · by_cases hxb : x < b
          · exact ⟨Ioo a b, List.mem_cons_of_mem _ List.mem_cons_self, hax, hxb⟩
          · have hxt : x ∈ ⋃ I ∈ cellsFrom b tail, I := by
              rw [hpart.cover]
              exact ⟨le_of_not_gt hxb, hx.2⟩
            obtain ⟨I, hI, hxI⟩ := mem_iUnion₂.1 hxt
            exact ⟨I, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hI), hxI⟩
    · intro I hI
      rcases List.mem_cons.1 hI with rfl | hrest
      · exact Or.inl ⟨a, rfl⟩
      rcases List.mem_cons.1 hrest with rfl | htailI
      · refine Or.inr ⟨a, b, rfl, fun x hx hmem => ?_⟩
        rcases List.mem_cons.1 hmem with he | hmem
        · exact hx.1.ne he.symm
        rcases List.mem_cons.1 hmem with he | hmem
        · exact hx.2.ne he
        · exact hx.2.not_ge ((List.pairwise_cons.1 (List.pairwise_cons.1 hs).2).1 x hmem).le
      · rcases hshape I htailI with hpoint | ⟨l, u, he, hgap⟩
        · exact Or.inl hpoint
        · refine Or.inr ⟨l, u, he, fun x hx hm => ?_⟩
          rcases List.mem_cons.1 hm with hxa | hm
          · exact hab.not_ge (hxa ▸ (hpart.subset htailI hx).1)
          · exact hgap x hx hm

/-- The sorted critical points and their intervening open intervals. -/
def cells : List (Set ℝ) :=
  match (critPoints rho mu beta q k tau).sort with
  | [] => []
  | a :: tail => cellsFrom a tail

private theorem cells_spec (ht : 0 ≤ tau) :
    CellPartition (cells rho mu beta q k tau) (Icc 0 (tau / 2)) ∧
      ∀ I ∈ cells rho mu beta q k tau, (∃ x, I = {x}) ∨
        ∃ l u, I = Ioo l u ∧ ∀ x ∈ I, x ∉ critSet rho mu beta q k tau := by
  let pts := critPoints rho mu beta q k tau
  have hz : (0 : ℝ) ∈ pts := by simp [pts, critPoints]
  have hhi : tau / 2 ∈ pts := by simp [pts, critPoints]
  have hmem (x : ℝ) : x ∈ pts.sort ↔ x ∈ critSet rho mu beta q k tau := Finset.mem_sort _
  have hz' := (hmem 0).2 hz
  have hhi' := (hmem (tau / 2)).2 hhi
  have hs := pts.sortedLT_sort.pairwise
  change CellPartition (match pts.sort with | [] => [] | a :: tail => cellsFrom a tail) _ ∧
    ∀ I ∈ (match pts.sort with | [] => [] | a :: tail => cellsFrom a tail), _
  cases he : pts.sort with
  | nil => simp [he] at hz'
  | cons a tail =>
    rw [he] at hz' hhi' hs
    have ha := (critSet_subset rho mu beta q k tau ht) ((hmem a).1 (he ▸ List.mem_cons_self))
    have ha0 : a = 0 := by
      rcases List.mem_cons.1 hz' with heq | hzTail
      · exact heq.symm
      · exact ((List.pairwise_cons.1 hs).1 0 hzTail).not_ge ha.1 |>.elim
    subst a
    have hub (x : ℝ) (hx : x ∈ 0 :: tail) : x ≤ tau / 2 :=
      (critSet_subset rho mu beta q k tau ht ((hmem x).1 (he ▸ hx))).2
    obtain ⟨hpart, hshape⟩ := cellsFrom_spec hs hhi' hub
    refine ⟨hpart, fun I hI => ?_⟩
    rcases hshape I hI with h | ⟨l, u, heq, hgap⟩
    · exact Or.inl h
    · exact Or.inr ⟨l, u, heq, fun x hx hcrit => hgap x hx (he ▸ (hmem x).2 hcrit)⟩

theorem cells_length_le : (cells rho mu beta q k tau).length ≤ 43 := by
  have hcard := critSet_ncard_le rho mu beta q k tau
  rw [critSet, ncard_coe_finset] at hcard
  have hlen := Finset.length_sort (s := critPoints rho mu beta q k tau) (· ≤ ·)
  unfold cells
  split
  · simp
  · rename_i a tail hl
    rw [hl] at hlen
    rw [cellsFrom_length]
    simp only [List.length_cons] at hlen
    omega

theorem cells_partition (ht : 0 ≤ tau) :
    CellPartition (cells rho mu beta q k tau) (Icc 0 (tau / 2)) :=
  (cells_spec rho mu beta q k tau ht).1

theorem cells_zero_trace : cells rho mu beta q k 0 = [{0}] := by
  have hpts : critPoints rho mu beta q k 0 = {0} := by
    ext r
    change (r ∈ critSet rho mu beta q k 0) ↔ r ∈ ({0} : Finset ℝ)
    rw [mem_critSet]
    simp only [zero_div, Icc_self, mem_singleton_iff, Finset.mem_singleton]
    tauto
  simp [cells, hpts, Finset.sort_singleton, cellsFrom]

/-- Equality of all three sign predicates, including the zero case. -/
def SameSign (x y : ℝ) : Prop :=
  (0 < x ↔ 0 < y) ∧ (x = 0 ↔ y = 0) ∧ (x < 0 ↔ y < 0)

theorem SameSign.nonneg {x y : ℝ} (h : SameSign x y) : 0 ≤ x ↔ 0 ≤ y := by
  simp only [← not_lt, h.2.2]

theorem SameSign.nonpos {x y : ℝ} (h : SameSign x y) : x ≤ 0 ↔ y ≤ 0 := by
  simp only [← not_lt, h.1]

private theorem sameSign_on_gap {p : ℝ[X]} {l u x y : ℝ}
    (hnz : ∀ z ∈ Ioo l u, p.eval z ≠ 0) (hx : x ∈ Ioo l u) (hy : y ∈ Ioo l u) :
    SameSign (p.eval x) (p.eval y) := by
  have noOpposite (a b : ℝ) (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u)
      (hna : p.eval a < 0) (hpb : 0 < p.eval b) : False := by
    by_cases hab : a ≤ b
    · obtain ⟨z, hz, hpz⟩ := intermediate_value_Icc hab p.continuousOn
        (show 0 ∈ Icc (p.eval a) (p.eval b) from ⟨hna.le, hpb.le⟩)
      exact hnz z ⟨ha.1.trans_le hz.1, hz.2.trans_lt hb.2⟩ hpz
    · obtain ⟨z, hz, hpz⟩ := intermediate_value_Icc' (le_of_not_ge hab) p.continuousOn
        (show 0 ∈ Icc (p.eval a) (p.eval b) from ⟨hna.le, hpb.le⟩)
      exact hnz z ⟨hb.1.trans_le hz.1, hz.2.trans_lt ha.2⟩ hpz
  have hxe := hnz x hx
  have hye := hnz y hy
  refine ⟨?_, iff_of_false hxe hye, ?_⟩
  · constructor
    · exact fun h => lt_of_le_of_ne (le_of_not_gt fun h' => noOpposite y x hy hx h' h) hye.symm
    · exact fun h => lt_of_le_of_ne (le_of_not_gt fun h' => noOpposite x y hx hy h' h) hxe.symm
  · constructor
    · exact fun h => lt_of_le_of_ne (le_of_not_gt fun h' => noOpposite x y hx hy h h') hye
    · exact fun h => lt_of_le_of_ne (le_of_not_gt fun h' => noOpposite y x hy hx h h') hxe

theorem cells_sign_invariant (ht : 0 ≤ tau) {I : Set ℝ}
    (hI : I ∈ cells rho mu beta q k tau) {r₁ r₂ : ℝ} (h₁ : r₁ ∈ I) (h₂ : r₂ ∈ I)
    {p : ℝ[X]} (hp : p ∈ signPolys rho mu beta q k tau) :
    SameSign (p.eval r₁) (p.eval r₂) := by
  by_cases hp0 : p = 0
  · simp [hp0, SameSign]
  obtain ⟨hpart, hshape⟩ := cells_spec rho mu beta q k tau ht
  rcases hshape I hI with ⟨x, rfl⟩ | ⟨l, u, rfl, hgap⟩
  · have he : r₁ = r₂ := (mem_singleton_iff.1 h₁).trans (mem_singleton_iff.1 h₂).symm
    simp [he, SameSign]
  · apply sameSign_on_gap _ h₁ h₂
    intro z hz hzero
    exact hgap z hz ((mem_critSet rho mu beta q k tau z).2
      (Or.inr (Or.inr ⟨hpart.subset hI hz, p, hp, hp0, hzero⟩)))

theorem cells_signTest_invariant (ht : 0 ≤ tau) {I : Set ℝ}
    (hI : I ∈ cells rho mu beta q k tau) {r₁ r₂ : ℝ} (h₁ : r₁ ∈ I) (h₂ : r₂ ∈ I) :
    SignTest rho mu beta q k tau r₁ ↔ SignTest rho mu beta q k tau r₂ := by
  have hs (p : ℝ[X]) (hp : p ∈ signPolys rho mu beta q k tau) :=
    cells_sign_invariant rho mu beta q k tau ht hI h₁ h₂ hp
  have hY := hs (YPoly rho mu beta q k tau) (by simp [signPolys])
  have hYr := hs (YPlusArPoly rho mu beta q k tau) (by simp [signPolys])
  have hB := hs (BPoly rho mu beta q k tau) (by simp [signPolys])
  have hBr := hs (BPlus2ArPoly rho mu beta q k tau) (by simp [signPolys])
  have hBy := hs (BMinus2YPoly rho mu beta q k tau) (by simp [signPolys])
  have hC := hs (CPoly rho mu beta q k tau) (by simp [signPolys])
  have hU := hs (UPoly rho mu beta q k tau) (by simp [signPolys])
  have hD := hs (DiscPoly rho mu beta q k tau) (by simp [signPolys])
  have hpart := cells_partition rho mu beta q k tau ht
  have hr₁ := hpart.subset hI h₁
  have hr₂ := hpart.subset hI h₂
  have hb₁ : 2 * r₁ ≤ tau := by linarith [hr₁.2]
  have hb₂ : 2 * r₂ ≤ tau := by linarith [hr₂.2]
  simp only [SignTest_iff_polys, hr₁.1, hr₂.1, hb₁, hb₂, true_and, hY.nonneg, hY.2.2,
    hYr.nonneg, hB.nonpos, hBr.nonneg, hBy.nonpos, hC.nonneg, hC.nonpos, hU.nonneg, hU.nonpos,
    hD.nonneg]

/-- A partition of the search interval with at most 43 cells on which the test is constant. -/
def SignCells43 (tau : ℝ) (test : ℝ → Prop) : Prop :=
  ∃ cs : List (Set ℝ), cs.length ≤ 43 ∧ CellPartition cs (Icc 0 (tau / 2)) ∧
    ∀ I ∈ cs, ∀ r₁ ∈ I, ∀ r₂ ∈ I, test r₁ ↔ test r₂

/-- At most 43 samples in the closed search interval suffice to decide existence. -/
def Sampling43 (tau : ℝ) (test : ℝ → Prop) : Prop :=
  ∃ samples : Finset ℝ, samples.card ≤ 43 ∧
    (∀ r ∈ samples, r ∈ Icc 0 (tau / 2)) ∧
    ((∃ r : ℝ, test r) ↔ ∃ r ∈ samples, test r)

theorem sign_cells_43 (ht : 0 ≤ tau) : SignCells43 tau (SignTest rho mu beta q k tau) :=
  ⟨cells _ _ _ _ _ _, cells_length_le _ _ _ _ _ _, cells_partition _ _ _ _ _ _ ht,
    fun _ hI _ hr₁ _ hr₂ => cells_signTest_invariant _ _ _ _ _ _ ht hI hr₁ hr₂⟩

theorem finite_sampling_43 (ht : 0 ≤ tau) : Sampling43 tau (SignTest rho mu beta q k tau) := by
  classical
  let cs := cells rho mu beta q k tau
  have hpart : CellPartition cs (Icc 0 (tau / 2)) := cells_partition rho mu beta q k tau ht
  let sample (I : ↥cs.toFinset) : ℝ :=
    (hpart.nonempty I.val (List.mem_toFinset.1 I.property)).choose
  have hsample (I : ↥cs.toFinset) : sample I ∈ I.val :=
    (hpart.nonempty I.val (List.mem_toFinset.1 I.property)).choose_spec
  let samples := cs.toFinset.attach.image sample
  refine ⟨samples, ?_, ?_, ?_⟩
  · calc
      samples.card ≤ cs.toFinset.attach.card := Finset.card_image_le
      _ = cs.toFinset.card := Finset.card_attach
      _ ≤ cs.length := List.toFinset_card_le cs
      _ ≤ 43 := cells_length_le rho mu beta q k tau
  · intro r hr
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.1 hr
    exact hpart.subset (List.mem_toFinset.1 I.property) (hsample I)
  · constructor
    · rintro ⟨r, hr⟩
      have hrange : r ∈ Icc 0 (tau / 2) := ⟨hr.1, by linarith [hr.2.1]⟩
      rw [← hpart.cover] at hrange
      obtain ⟨I, hI, hrI⟩ := mem_iUnion₂.1 hrange
      let J : ↥cs.toFinset := ⟨I, List.mem_toFinset.2 hI⟩
      refine ⟨sample J, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_⟩
      exact (cells_signTest_invariant rho mu beta q k tau ht hI hrI (hsample J)).1 hr
    · rintro ⟨r, _, hr⟩
      exact ⟨r, hr⟩

/-- The sign test for one of the four assignments in `BranchRCondition`. -/
def AssignmentSignTest (lam : Spec5) (swapPositive swapNegative : Bool) (r : ℝ) : Prop :=
  let mu := if swapPositive then lam 2 else lam 1
  let beta := if swapPositive then lam 1 else lam 2
  let q := -(if swapNegative then lam 4 else lam 3)
  let k := -(if swapNegative then lam 3 else lam 4)
  SignTest (lam 0) mu beta q k (trace5 lam) r

end BranchR

theorem branchRCondition_iff_exists_assignment (lam : Spec5) :
    BranchRCondition lam ↔ ∃ (swapPositive swapNegative : Bool) (r : ℝ),
      BranchR.AssignmentSignTest lam swapPositive swapNegative r :=
  Iff.rfl

theorem branchR_assignment_cells (lam : Spec5) (swapPositive swapNegative : Bool)
    (ht : 0 ≤ trace5 lam) :
    BranchR.SignCells43 (trace5 lam) (BranchR.AssignmentSignTest lam swapPositive swapNegative) := by
  exact BranchR.sign_cells_43 _ _ _ _ _ _ ht

theorem branchR_finite_sampling (lam : Spec5) (swapPositive swapNegative : Bool)
    (ht : 0 ≤ trace5 lam) :
    BranchR.Sampling43 (trace5 lam) (BranchR.AssignmentSignTest lam swapPositive swapNegative) :=
  BranchR.finite_sampling_43 _ _ _ _ _ _ ht

theorem branchR_criterion_cells_43 (lam : Spec5) (ht : 0 ≤ trace5 lam)
    (swapPositive swapNegative : Bool) :
    BranchR.SignCells43 (trace5 lam) (BranchR.AssignmentSignTest lam swapPositive swapNegative) ∧
    BranchR.Sampling43 (trace5 lam) (BranchR.AssignmentSignTest lam swapPositive swapNegative) :=
  ⟨branchR_assignment_cells lam swapPositive swapNegative ht,
    branchR_finite_sampling lam swapPositive swapNegative ht⟩

end
end Sniep5
