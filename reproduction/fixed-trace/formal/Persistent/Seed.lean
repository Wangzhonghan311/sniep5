module
public import Persistent.Split
@[expose] public section
namespace Persistent

structure Seed (p q A B C D E P z u k t : ℝ) : Prop extends CycleData p q A B C D E P where
  hpos : 0 < q
  hk : 0 < k
  ht : 0 ≤ t
  ht' : t < 1
  hu : 1 < 2*u
  hz : p < z
  eu : u=1-t+2*(p*q)*t^2
  eD : (2*u-1)*D=z^2-z+p*q
  ek : k*(1-t+(p*q)*t^2)=u*D
  eA : A=k*(1-t*p)
  eB : B=k*(1-t*q)
  eC : C*(u-t*q)=(u*z-t*(p*q))*(z-q)
  eE : E*(u-t*p)=(u*z-t*(p*q))*(z-p)
  eP : P=k*D*(u*z-t*(p*q))

variable {p q A B C D E P l m η : ℝ}
set_option maxHeartbeats 1600000 in
theorem get_seed (h : Remaining p q A B C D E P l m η) :
    ∃ z u k t, Seed p q A B C D E P z u k t := by
  obtain ⟨k,t,hk,ht,eA,eB,de,ke⟩ := get_k h
  have hp := h.hp
  have hq := h.hpos
  have hd := h.hd
  have hP := h.hP
  have pq := h.pq
  have qp := h.po
  have el := (h.pos hq).1
  have em := h.e4
  let u := 1-t+2*(p*q)*t^2
  let H := 1-t+(p*q)*t^2
  have eu : u=1-t+2*(p*q)*t^2 := rfl
  have ab : A*B=k^2*H := by
    rw [eA,eB]
    unfold H
    linear_combination -k^2*t*pq
  have eη : η=k*(1-u) := by
    apply mul_left_cancel₀ hk.ne'
    rw [show 2*A*B=2*(A*B) by ring,ab,eA,eB] at ke
    unfold H at ke
    unfold u
    linear_combination -ke-k^2*t*pq
  have ku : D*(k*u)=A*B := by rw [← de,eη]; ring
  have ek : k*H=u*D := by
    apply mul_left_cancel₀ hk.ne'
    linarith only [ab,ku]
  have hu : 0 < u := pos_of_mul_pos_right (pos_of_mul_pos_right
    (ku.symm ▸ mul_pos h.ha h.hb) hd.le) hk.le
  have hH : 0 < H := pos_of_mul_pos_right (ek.symm ▸ mul_pos hu hd) hk.le
  have cl : k*(u-t*p)=l*C := by rw [← el,eA,eη]; ring
  have me : k*(u-t*q)=m*E := by rw [← em,eB,eη]; ring
  have up : 0 < u-t*p := pos_of_mul_pos_right (cl.symm ▸ mul_pos h.hl h.hc) hk.le
  have uq : 0 < u-t*q := pos_of_mul_pos_right (me.symm ▸ mul_pos h.hm h.he) hk.le
  have ht' : t < 1 := by
    have ap : 0 < 1-t*p := pos_of_mul_pos_right (eA ▸ h.ha) hk.le
    have h1 : 0 ≤ p*t^2*(1-2*q) := mul_nonneg (by positivity) (by linarith)
    apply lt_of_sub_pos
    apply pos_of_mul_pos_left _ ap.le
    unfold u at up
    linarith only [up,h1]
  have uv : (u-t*p)*(u-t*q)=(2*u-1)*H := by
    unfold u H
    rw [show q=1-p by linarith]
    ring
  have hu' : 1 < 2*u := sub_pos.mp (pos_of_mul_pos_left (uv ▸ mul_pos up uq) hH.le)
  let x := P/(k*D)
  have hx : 0 < x := by unfold x; positivity
  have ex : P=x*(k*D) := (div_mul_cancel₀ _ (mul_pos hk hd).ne').symm
  let z := (x+t*(p*q))/u
  have ez : u*z=x+t*(p*q) := mul_div_cancel₀ _ hu.ne'
  have xe : u*z-t*(p*q)=x := by linarith only [ez]
  have xl : x*l=u*(z-p) := by
    have a := h.e1
    rw [show p*m*D*E=p*D*(m*E) by ring,← me,ex] at a
    apply mul_left_cancel₀ (mul_pos hk hd).ne'
    linear_combination a-k*D*ez
  have xm : x*m=u*(z-q) := by
    have a := h.e2
    rw [show q*l*C*D=q*D*(l*C) by ring,← cl,ex] at a
    apply mul_left_cancel₀ (mul_pos hk hd).ne'
    linear_combination a-k*D*ez
  have hz : p < z := sub_pos.mp (pos_of_mul_pos_right (xl ▸ mul_pos hx h.hl) hu.le)
  have ce : x^2*k=u*C*E := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd.ne')
    apply mul_left_cancel₀ hk.ne'
    have pr := h.pr
    rw [ex,show A*B*C*D*E=(A*B)*C*D*E by ring,← ku] at pr
    linear_combination pr
  have eC : C*(u-t*q)=x*(z-q) := by
    apply mul_left_cancel₀ (mul_pos hk hu).ne'
    linear_combination u*C*me-m*ce+k*x*xm
  have eE : E*(u-t*p)=x*(z-p) := by
    apply mul_left_cancel₀ (mul_pos hk hu).ne'
    linear_combination u*E*cl-l*ce+k*x*xl
  have eD : (2*u-1)*D=z^2-z+p*q := by
    apply mul_left_cancel₀ (mul_pos hu (pow_pos hx 2)).ne'
    linear_combination (2*u-1)*x^2*(-ek)-k*x^2*uv+(u-t*p)*(u-t*q)*ce+
      u*E*(u-t*p)*eC+u*x*(z-q)*eE-u*x^2*z*pq
  refine ⟨z,u,k,t,h.toCycleData,hq,hk,ht,ht',hu',hz,eu,eD,ek,eA,eB,?_,?_,?_⟩
  · rwa [xe]
  · rwa [xe]
  · rw [xe,ex]; ring
end Persistent
