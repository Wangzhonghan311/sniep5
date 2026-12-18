module
public import Persistent.Rotate
public import Persistent.Flat
@[expose] public section
namespace Persistent
open Matrix Sniep5
variable {l d w : Spec} {μ : ℝ}
def Sparse (l : Spec) : Prop :=
  ∃ p q w, 0 < p ∧ 0 ≤ q ∧ q ≤ p ∧ Pentagon l ![p,0,q,0,0] w

def reverse5 : Equiv.Perm (Fin 5) where
  toFun := ![0,4,3,2,1]
  invFun := ![0,4,3,2,1]
  left_inv := by decide
  right_inv := by decide

def reverseEdge : Fin 5 → Fin 5 := ![4,3,2,1,0]

theorem Pentagon.rev0 (s : Pentagon l d w) :
    Pentagon l (d ∘ reverse5) (w ∘ reverseEdge) := by
  refine ⟨fun _ => s.hd _,fun _ => s.hw _,?_⟩
  have eq : stdCycle5 (d ∘ reverse5) (w ∘ reverseEdge) =
      (stdCycle5 d w).submatrix reverse5 reverse5 := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [Matrix.submatrix_apply,stdCycle5,cycle5,reverse5,reverseEdge]
  rw [eq]
  exact (charpoly_submatrix_equiv _ _).trans s.hs

theorem Pentagon.rev (s : Pentagon l d w) (i : Fin 5) :
    Pentagon l ((d ∘ rotation5 i) ∘ reverse5) ((w ∘ rotation5 i) ∘ reverseEdge) :=
  (s.rot i).rev0

theorem sep_ordered (b : Boundary l) (s : Pentagon l d w) (hm : 0 ≤ μ)
    (h0 : μ < d 0) (h1 : d 1=μ) (h2 : μ ≤ d 2) (h3 : d 3=μ) (h4 : d 4=μ)
    (ho : d 2 ≤ d 0) : Sparse l := by
  rcases hm.eq_or_lt with rfl|hp
  · refine ⟨d 0,d 2,w,h0,h2,ho,?_⟩
    have ed : ![d 0,0,d 2,0,0] = d := by ext i; fin_cases i <;> simp [h1,h3,h4]
    rwa [ed]
  · exact (forbid_three b s (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (le_max_of_le_left ho)).elim

theorem separated (b : Boundary l) (s : Pentagon l d w) (hm : 0 ≤ μ)
    (h0 : μ < d 0) (h1 : d 1=μ) (h2 : μ ≤ d 2) (h3 : d 3=μ) (h4 : d 4=μ) :
    Sparse l := by
  rcases le_or_gt (d 2) (d 0) with he|he
  · exact sep_ordered b s hm h0 h1 h2 h3 h4 he
  · exact sep_ordered b (s.rev 2) hm (h0.trans he) h1 h0.le h4 h3 he.le

theorem triple (b : Boundary l) (s : Pentagon l d w) (hm : 0 ≤ μ)
    (h0 : μ < d 0) (h1 : μ < d 1) (h2 : μ < d 2) (h3 : d 3=μ) (h4 : μ ≤ d 4) :
    False := by
  subst μ
  rcases le_or_gt (d 2) (max (d 0) (d 4)) with h|h
  · exact forbid_three b s h0 h1.le h2.le (hm.trans_lt h1) (hm.trans_lt h2) h
  obtain ⟨h02,h42⟩ := max_lt_iff.mp h
  rcases h4.eq_or_lt with e|e
  · exact forbid_three b (s.rev 2) (e ▸ h2 : d 4 < d 2) (by change d 4 ≤ d 1; linarith)
      (by change d 4 ≤ d 0; linarith) (hm.trans_lt h1) (hm.trans_lt h0)
      (le_max_of_le_left h02.le)
  · exact forbid_three b (s.rev 1) h1 h0.le e.le (hm.trans_lt h0)
      (hm.trans_lt e) (le_max_of_le_right h42.le)

private theorem masks : ∀ p : Fin 5 → Bool, (∃ k, p k=false) →
    (∀ k, p k=false) ∨ ∃ i : Fin 5, p i=true ∧
    ((p (i+1)=false ∧ p (i+3)=false ∧ p (i+4)=false) ∨
    (p (i+1)=true ∧ p (i+2)=false ∧ p (i+4)=false) ∨
    (p (i+1)=true ∧ p (i+2)=true ∧ p (i+3)=false)) := by decide

theorem sparse (b : Boundary l) : Sparse l := by
  obtain ⟨d,w,s⟩ := b.pentagon
  obtain ⟨k,_,min⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  have low (j : Fin 5) : d k ≤ d j := min j (Finset.mem_univ _)
  have hm := s.hd k
  let p := fun j => decide (d k < d j)
  have z (j) (h : p j=false) : d j=d k :=
    le_antisymm (le_of_not_gt (of_decide_eq_false h)) (low j)
  rcases masks p ⟨k,by simp [p]⟩ with hall|⟨i,hi,pat⟩
  · have e (j) := z j (hall j)
    have hp : 0 < d k := by
      have hl := b.hl.1
      rw [← s.hs.trace_eq] at hl
      simp [trace,diag,stdCycle5,cycle5,Fin.sum_univ_succ,e] at hl
      linarith
    exact (flat_impossible b s (fun j => hp.trans_eq (e j).symm)
      (fun j => (e j).trans (e 0).symm)).elim
  have pos : d k < d i := of_decide_eq_true hi
  have a := s.rot i
  have h0 : d k < (d ∘ rotation5 i) 0 := by simpa [rotation5] using pos
  rcases pat with ⟨h1,h3,h4⟩|⟨h1,h2,h4⟩|⟨h1,h2,h3⟩
  · exact separated b a hm h0 (z _ h1) (low _) (z _ h3) (z _ h4)
  · obtain ⟨u,w',hu,h⟩ := rotate_pair b a hm h0 (of_decide_eq_true h1) (z _ h2) (z _ h4)
    exact separated b (h.rot 1) hm hu rfl (low _) rfl rfl
  · exact (triple b a hm h0 (of_decide_eq_true h1) (of_decide_eq_true h2) (z _ h3) (low _)).elim
end Persistent
