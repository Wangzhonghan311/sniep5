module
public import Persistent.Chart
public import Persistent.Seed
public section
namespace Persistent
variable {p q A B C D E P z u k t K J L N : ℝ}

set_option maxHeartbeats 4800000 in
theorem forward_chart (h : Seed p q A B C D E P z u k t)
    (eK : K=A+B+C+D+E-p*q) (eJ : J=q*A+p*B+p*C+q*E+D)
    (eL : L=A*C+B*E+C*E+D*(A+B-p*q)) (eN : N=D*(q*A+p*B)+2*P) :
    Chart K J L N z (p*q) D u k t := by
  have pq := h.pq
  have po := h.po
  have hp := h.hp
  have hq := h.hpos
  have hu := h.hu
  have hk := h.hk
  have ht := h.ht
  have ht' := h.ht'
  have hd := h.hd
  have eq : q=1-p := by linarith
  let H := 1-t+p*q*t^2
  let δ := (2*u-1)*H
  let m := z^2-z+p*q
  let x := u*z-t*(p*q)
  have hh : 0 < H := add_pos_of_pos_of_nonneg (by linarith) (by positivity)
  have hδ : 0 < δ := mul_pos (by linarith) hh
  have uv : δ=(u-t*p)*(u-t*q) := by unfold δ H; rw [h.eu,eq]; ring
  have eD : D=m*H/δ := by
    apply (eq_div_iff hδ.ne').mpr
    unfold δ m
    linear_combination H*h.eD
  have ek : k=u*m/δ := by
    apply (eq_div_iff hδ.ne').mpr
    unfold δ m H
    linear_combination (2*u-1)*h.ek+u*h.eD
  have eC : C=x*(z-q)*(u-t*p)/δ := by
    apply (eq_div_iff hδ.ne').mpr
    rw [uv]; unfold x; linear_combination (u-t*p)*h.eC
  have eE : E=x*(z-p)*(u-t*q)/δ := by
    apply (eq_div_iff hδ.ne').mpr
    rw [uv]; unfold x; linear_combination (u-t*q)*h.eE
  refine ⟨mul_pos hp hq,by nlinarith [sq_nonneg (p-q)],hd,hu,hk,ht,ht',h.eu,h.eD,h.ek,?_,?_,?_,?_⟩
  · rw [eK,h.eA,h.eB,eC,eE,ek,eD]
    field_simp
    unfold δ x m H
    rw [h.eu,eq]; ring
  · rw [eJ,h.eA,h.eB,eC,eE,ek,eD]
    field_simp
    unfold δ x m H
    rw [h.eu,eq]; ring
  · rw [eL,h.eA,h.eB,eC,eE,ek,eD]
    field_simp
    unfold δ x m H
    rw [h.eu,eq]; ring
  · rw [eN,h.eA,h.eB,h.eP,ek,eD]
    field_simp
    unfold H
    rw [h.eu,eq]; ring
end Persistent
