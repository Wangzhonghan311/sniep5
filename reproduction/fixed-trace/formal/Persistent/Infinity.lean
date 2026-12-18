module
public import Persistent.Leading
public section
namespace Persistent.Weighted
open Polynomial
noncomputable section
local notation "π₀" => (evalRingHom (0:ℝ))
variable (U Q T : ℝ)
set_option maxHeartbeats 2400000

theorem jets (x : ℝ[X]) (hx : x.eval 0=1) (dx : x.derivative.eval 0= -(U+4)/2) :
    let w := W (C U) (C Q) (C T) (C (1/2)) 1 X x
    let r := Z (C U) (C Q) (C T) (C (1/2)) 1 X x
    let y := Y (C U) (C Q) (C T) (C (1/2)) 1 X x
    let d := D (C U) (C Q) (C T) 1 X x
    let b := B (C U) (C Q) (C T) 1 X x
    let p := g (C U) (C Q) (C T) (C (1/2)) 1 X x
    d.eval 0= -6 ∧ b.eval 0=6 ∧ w.eval 0=0 ∧ w.derivative.eval 0= -3*U/2 ∧
    r.eval 0=0 ∧ r.derivative.eval 0= -18*U ∧ X^2 ∣ y ∧ X^2 ∣ p := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,zero2 ?_ ?_,zero2 ?_ ?_⟩
  all_goals
    simp [g,Y,Z,W,B,D,n,K,J,s,derivative_mul,derivative_pow,hx,dx]
  all_goals ring_nf
  trivial

theorem leading_value (x : ℝ[X]) (hx : x.eval 0=1) (dx : x.derivative.eval 0= -(U+4)/2) :
    ∃ r : ℝ[X], (F (C U) (C Q) (C T) (C (1/2)) 1 X).eval x=X^3*r ∧
      r.eval 0=34992*U^2 := by
  obtain ⟨hd,hb,hw,dw,hz,dz,⟨y,ey⟩,_⟩ := jets U Q T x hx dx
  rw [← coeff_zero_eq_eval_zero] at hw hz
  obtain ⟨w,ew⟩ := X_dvd_iff.mpr hw
  obtain ⟨z,ez⟩ := X_dvd_iff.mpr hz
  rw [ew,derivative_mul] at dw
  rw [ez,derivative_mul] at dz
  simp at dw dz
  let d := D (C U) (C Q) (C T) 1 X x
  let b := B (C U) (C Q) (C T) 1 X x
  let m := n (C U) (C Q) (C T) 1 X x
  refine ⟨X*m*y^2-s 1 X*w*d*z*(X*z-d*b),?_,?_⟩
  · rw [evalF]
    unfold f
    dsimp only
    rw [ey,ez,ew]
    unfold m d b
    ring
  · simp [s,d,b,hd,hb,dw,dz]; ring

end
end Persistent.Weighted
