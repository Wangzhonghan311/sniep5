module
public import Persistent.Fiber
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Persistent.Fiber
open Polynomial
noncomputable section

set_option maxHeartbeats 1500000
theorem at_pair (r a b c d z H : ℝ) (hp : pair r a b c d z H) :
    (F (r+a) (c*d-b*(c+d)) (b*c*d) z).eval H = 0 ∧
    (G (r+a) (c*d-b*(c+d)) (b*c*d) z).eval H = 0 := by
  rcases hp with ⟨_,_,_,hf,hg,_⟩
  simp only [F,G,part,Y,Z,W,B,D,n,K,J,eval_sub,eval_C,eval_X,eval_add,
    eval_pow,eval_mul,eval_ofNat]
  have e (x : ℝ) : (1/2:ℝ)*x=x/2 := by ring
  simp only [e,show (r+a-1)*H-( (r+a)*(c*d-b*(c+d))+b*c*d)=
    (r+a-1)*H-(r+a)*(c*d-b*(c+d))-b*c*d by ring]
  constructor
  · exact sub_eq_zero.mpr hf
  · exact sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr hg)

theorem projects (r a b c d z H : ℝ) (hp : pair r a b c d z H) :
    resultant (F (r+a) (c*d-b*(c+d)) (b*c*d) z)
      (G (r+a) (c*d-b*(c+d)) (b*c*d) z) 7 4 = 0 := by
  obtain ⟨hf,hg⟩ := at_pair r a b c d z H hp
  obtain ⟨p,q,_,_,e⟩ := exists_mul_add_mul_eq_C_resultant
    (F (r+a) (c*d-b*(c+d)) (b*c*d) z) (G (r+a) (c*d-b*(c+d)) (b*c*d) z)
    (degF ..) (degG ..) (by decide)
  have eq := congrArg (eval H) e
  simpa [hf,hg] using eq.symm

theorem seven (r a b c d z : ℝ) (hu : 2 < r+a) :
    {H | pair r a b c d z H}.Finite ∧ {H | pair r a b c d z H}.ncard ≤ 7 := by
  classical
  by_cases hz : 1/2 < z
  · let p := F (r+a) (c*d-b*(c+d)) (b*c*d) z
    have hn : p ≠ 0 := fiber_ne_zero _ _ _ _ hu hz
    have sub : {H | pair r a b c d z H} ⊆ (p.roots.toFinset : Set ℝ) := by
      intro H h
      exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (at_pair r a b c d z H h).1)
    refine ⟨(Finset.finite_toSet _).subset sub, (Set.ncard_le_ncard sub (by simp)).trans ?_⟩
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' p).trans (degF ..))
  · have h : {H | pair r a b c d z H} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hp => hz hp.1
    simp [h]
end
end Persistent.Fiber
