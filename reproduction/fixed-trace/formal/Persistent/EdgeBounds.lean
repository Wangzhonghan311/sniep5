module
public import Persistent.Pentagon
public section
namespace Persistent
open Matrix Sniep5
variable {l d w : Spec}
set_option maxHeartbeats 1000000 in
theorem edge_bound (b : Boundary l) (s : Pentagon l d w) :
    (d 1+d 2+d 3+d 4)*(d 0+d 2+d 3+d 4) < w 0^2 := by
  let T := d 0+d 1+d 2+d 3+d 4
  have ht : T < l 2 := by
    have hl := b.hl.2
    rw [← s.hs.trace_eq] at hl
    simpa [T,trace,diag,stdCycle5,cycle5,Fin.sum_univ_succ,add_assoc] using hl
  by_contra! he
  have h0 := s.hd 0
  have h1 := s.hd 1
  have h2 := s.hd 2
  have h3 := s.hd 3
  have h4 := s.hd 4
  have hx := s.hw 0
  have ha : 0 < T-d 0 := by
    rcases (show 0 ≤ T-d 0 by unfold T; linarith).eq_or_lt with h|h
    · have e : d 1+d 2+d 3+d 4=0 := by unfold T at h; linarith
      rw [e,zero_mul] at he; nlinarith
    · exact h
  let B : Matrix (Fin 5) (Fin 3) ℝ := !![1,0,0; 0,1,0; 0,0,0; 0,0,1; 0,0,0]
  apply ht.not_ge
  apply s.hs.third_le_of_compression s.nn.1 b.ho B
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_succ]
  intro x
  have hq := quadratic2_nonneg (u:=x 0) (v:=x 1) (B:= -w 0) (D:=T-d 1) ha
    (by unfold T; linarith only [he])
  have hp := mul_nonneg (show 0 ≤ T-d 3 by unfold T; linarith) (sq_nonneg (x 2))
  simp [B,stdCycle5,cycle5, Matrix.mulVec,dotProduct,Matrix.mul_apply,Fin.sum_univ_succ]
  linarith only [hq,hp]

theorem adjacent_bound (b : Boundary l) (s : Pentagon l d w) {μ : ℝ}
    (hμ : 0 ≤ μ) (ha : μ ≤ d 0) (hb : μ ≤ d 1) : (d 0-μ)*(d 1-μ)<w 0^2 := by
  have h2 := s.hd 2
  have h3 := s.hd 3
  have h4 := s.hd 4
  rw [mul_comm]
  exact lt_of_le_of_lt (mul_le_mul (by linarith) (by linarith) (by linarith)
    (by linarith)) (edge_bound b s)

theorem other_bound (b : Boundary l) (s : Pentagon l d w) {μ : ℝ}
    (hμ : 0 ≤ μ) (hc : μ ≤ d 2) (h : d 2 ≤ max (d 0) (d 4)) : d 2-μ < w 1 := by
  have h0 := s.hd 0
  have h3 := s.hd 3
  have h4 := s.hd 4
  have he : (d 2+d 3+d 4+d 0)*(d 1+d 3+d 4+d 0)<w 1^2 := edge_bound b (s.rot 1)
  have h2 := s.hd 1
  have hh : (d 2-μ)^2<w 1^2 := by
    rw [sq]
    apply lt_of_le_of_lt _ he
    apply mul_le_mul _ _ (by linarith) (by linarith)
    · linarith
    · rcases le_max_iff.mp h with h|h <;> linarith
  nlinarith [s.hw 1]
end Persistent
