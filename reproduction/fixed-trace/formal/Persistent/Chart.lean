module
public import Persistent.Inverse
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section
namespace Persistent

structure Edges (K J L N p q A B C D E P : ℝ) : Prop where
  hp : 0 < p
  hq : 0 < q
  pq : p+q=1
  ha : 0 < A
  hb : 0 < B
  hc : 0 < C
  hd : 0 < D
  he : 0 < E
  hP : 0 < P
  prod : P^2=A*B*C*D*E
  eK : K=A+B+C+D+E-p*q
  eJ : J=q*A+p*B+p*C+q*E+D
  eL : L=A*C+B*E+C*E+D*(A+B-p*q)
  eN : N=D*(q*A+p*B)+2*P

set_option maxHeartbeats 5000000 in
theorem reconstruct {K J L N z n D u k t : ℝ} (hz : 1/2 < z)
    (h : Chart K J L N z n D u k t) :
    ∃ p q A B C E P, Edges K J L N p q A B C D E P := by
  obtain ⟨hn,hn',hd,hu,hk,ht,ht',eu,ed,ek,eK,eJ,eL,eN⟩ := h
  let p := (1+Real.sqrt (1-4*n))/2
  let q := 1-p
  have hp : 1/2 ≤ p := by unfold p; linarith [Real.sqrt_nonneg (1-4*n)]
  have hp0 : 0 < p := by linarith
  have pq : p+q=1 := by unfold q; ring
  have en : n=p*q := by
    unfold q p
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1-4*n)]
  have hq : 0 < q := pos_of_mul_pos_right (en ▸ hn : 0 < p*q) hp0.le
  have hqp : q ≤ p := by linarith
  have hzq : 0 < z-q := by linarith
  let H := 1-t+n*t^2
  let δ := (2*u-1)*H
  let m := z^2-z+n
  let x := u*z-t*n
  have hh : 0 < H := add_pos_of_pos_of_nonneg (by linarith) (by positivity)
  have hδ : 0 < δ := mul_pos (by linarith) hh
  have em : m=(z-p)*(z-q) := by unfold m; rw [en]; unfold q; ring
  have hm : 0 < m := by unfold m; rw [← ed]; exact mul_pos (by linarith) hd
  have hzp : 0 < z-p := pos_of_mul_pos_left (em ▸ hm : 0 < (z-p)*(z-q)) hzq.le
  have eδ : δ=(u-t*p)*(u-t*q) := by
    unfold δ H
    rw [eu,en]
    unfold q
    ring
  have hq' : 0 < u-t*q := by nlinarith
  have hp' : 0 < u-t*p := pos_of_mul_pos_left (eδ ▸ hδ : 0 < (u-t*p)*(u-t*q)) hq'.le
  have hu0 : 0 < u := by linarith
  have hx : 0 < x := by
    unfold x
    rw [en]
    nlinarith only [mul_pos hu0 hzp,mul_pos hp0 hq']
  have eD : D=m*H/δ := by
    apply (eq_div_iff hδ.ne').mpr
    unfold δ m
    linear_combination H*ed
  have ek' : k=u*m/δ := by
    apply (eq_div_iff hδ.ne').mpr
    unfold δ m H
    linear_combination (2*u-1)*ek+u*ed
  let A := k*(1-t*p)
  let B := k*(1-t*q)
  let C := x*(z-q)*(u-t*p)/δ
  let E := x*(z-p)*(u-t*q)/δ
  let P := k*D*x
  have hA : 0 < A := mul_pos hk (by nlinarith)
  have hB : 0 < B := mul_pos hk (by nlinarith)
  have hC : 0 < C := by unfold C; positivity
  have hE : 0 < E := by unfold E; positivity
  have hP : 0 < P := by unfold P; positivity
  refine ⟨p,q,A,B,C,E,P,hp0,hq,pq,hA,hB,hC,hd,hE,hP,?_,?_,?_,?_,?_⟩
  · have ab : A*B=k^2*H := by unfold A B H; rw [en]; unfold q; ring
    have ce : C*E=x^2*m/δ := by
      unfold C E
      field_simp
      rw [eδ,em]
      ring
    rw [ab,show k^2*H*C*D*E=k^2*H*(C*E)*D by ring,ce]
    unfold P
    rw [eD]
    ring
  · rw [eK]
    unfold A B C E
    rw [ek',eD]
    field_simp
    unfold δ x m H
    rw [eu,en]
    unfold q
    ring
  · rw [eJ]
    unfold A B C E
    rw [ek',eD]
    field_simp
    unfold δ x m H
    rw [eu,en]
    unfold q
    ring
  · rw [eL]
    unfold A B C E
    rw [ek',eD]
    field_simp
    unfold δ x m H
    rw [eu,en]
    unfold q
    ring
  · rw [eN]
    unfold A B P x
    rw [ek',eD]
    field_simp
    unfold H
    rw [eu,en]
    unfold q
    ring
end Persistent
