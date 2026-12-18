module
public import Persistent.Perron
public import Persistent.Cycle
public section
namespace Persistent
open Matrix Sniep5
local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ
set_option maxHeartbeats 800000

theorem energy_strict {Y : Mat} {p w : Spec5} {α : ℝ} (hy : IsSymmNonneg5 Y)
    (hp : ∀ i, 0 < p i) (hw : w ⬝ᵥ w=1) (ho : w ⬝ᵥ p=0)
    (he : Y *ᵥ p = α • p)
    (ec : ∃ σ : Equiv.Perm (Fin 5), ∀ i, 0 < Y (σ i) (σ (i+1))) :
    w ⬝ᵥ (Y *ᵥ w) < α := by
  let r (i : Fin 5) := w i/p i
  have er i : w i = r i*p i := (div_mul_cancel₀ _ (hp i).ne').symm
  obtain ⟨σ,hσ⟩ := ec
  obtain ⟨k,hk⟩ : ∃ k, r (σ k) ≠ r (σ (k+1)) := by
    by_contra! h
    have hh (i : Fin 5) : r i=r (σ 0) := by
      obtain ⟨j,rfl⟩ := σ.surjective i
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      norm_num at h0 h1 h2 h3
      fin_cases j <;> simp <;> linarith
    have heq : w = r (σ 0) • p := by
      ext i
      rw [er i,hh i]; rfl
    have hzero := congrArg (fun x => w ⬝ᵥ x) heq
    simp [ho,hw,dotProduct_smul] at hzero
  let D i j := Y i j*p i*p j*(r i-r j)^2
  have pos i j : 0 ≤ D i j := mul_nonneg
    (mul_nonneg (mul_nonneg (hy.2 i j) (hp i).le) (hp j).le) (sq_nonneg _)
  have htotal : 0 < ∑ i, ∑ j, D i j := by
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ => pos i j))
      ⟨σ k,Finset.mem_univ _,?_⟩
    exact Finset.sum_pos' (fun j _ => pos _ j) ⟨σ (k+1), Finset.mem_univ _,
      mul_pos (mul_pos (mul_pos (hσ k) (hp _)) (hp _)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))⟩
  let T i j := w i*r i*(Y i j*p j)
  have ht : ∑ i, ∑ j, T i j = α := by
    calc
      _ = ∑ i, w i*r i*(Y *ᵥ p) i := by simp [T,mulVec,dotProduct,Finset.mul_sum]
      _ = α*(w ⬝ᵥ w) := by
        rw [he,dotProduct,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.smul_apply,smul_eq_mul]
        rw [er i]
        ring
      _ = _ := by rw [hw,mul_one]
  have hid : ∑ i, ∑ j, D i j = α+α-2*(w ⬝ᵥ (Y *ᵥ w)) := by
    have ht' : ∑ i, ∑ j, T j i = α := by rw [Finset.sum_comm]; exact ht
    rw [show α+α=(∑ i, ∑ j, T i j)+(∑ i, ∑ j, T j i) by rw [ht,ht']]
    simp only [dotProduct,mulVec,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [D,T]
    rw [hy.1.apply i j,er i,er j]
    ring
  linarith only [hid,htotal]
end Persistent
