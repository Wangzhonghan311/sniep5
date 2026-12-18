module
public import Persistent.Comm
@[expose] public section
namespace Persistent

structure CycleData (p q A B C D E P : ℝ) : Prop where
  hp : 0 < p
  hq : 0 ≤ q
  po : q ≤ p
  pq : p+q=1
  ha : 0 < A
  hb : 0 < B
  hc : 0 < C
  hd : 0 < D
  he : 0 < E
  hP : 0 < P
  pr : P^2=A*B*C*D*E

structure Remaining (p q A B C D E P l m η : ℝ) : Prop extends
    CycleData p q A B C D E P, Comm p q A B C D E P l m η where
  hpos : 0 < q
  key : D*(A*B+(A-η)*(B-η))=A*B*(A+B-η)

variable {p q A B C D E P l m η : ℝ}
set_option maxHeartbeats 900000 in
theorem split_cycle (h : CycleData p q A B C D E P) (r : Comm p q A B C D E P l m η) :
    (q=0 ∧ E=A ∧ D=B) ∨ (p=q ∧ A=B ∧ C=E) ∨ Remaining p q A B C D E P l m η := by
  have hp := h.hp
  have hP := h.hP
  have hd := h.hd
  have hl := r.hl
  have hm := r.hm
  have he := h.he
  have hc := h.hc
  have h1 : 0 < 1-l := pos_of_mul_pos_right (r.e1 ▸ (by positivity : 0 < p*m*D*E)) hP.le
  rcases h.hq.eq_or_lt with hq|hq
  · have em : m=1 := by
      have h2 := r.e2
      rw [← hq,zero_mul,zero_mul,zero_mul] at h2
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h2.symm).resolve_left hP.ne')).symm
    have ed : D=B := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (1-l)*(D-B)=0 by rw [r.e3,em]; ring)).resolve_left h1.ne'
    refine Or.inl ⟨hq.symm,?_,ed⟩
    apply mul_left_cancel₀ (mul_pos hp hd).ne'
    have e := r.e0
    have e' := r.e1
    rw [← hq,← ed,em] at e
    rw [em] at e'
    linarith only [e,e']
  obtain ⟨eA,ad,bd⟩ := r.pos hq
  have eB := r.e4
  have el : p*D*(B-η)=P*(1-l) := by rw [eB,← r.e1]; ring
  have em : q*D*(A-η)=P*(1-m) := by rw [eA,← r.e2]; ring
  have eq1 : p*(D*(B-η)-A*B)=q*(D*(A-η)-A*B) := by linarith only [el,em,r.e0]
  have eq2 : p*(B-η)*(D-B)=q*(A-η)*(D-A) := by
    apply mul_left_cancel₀ hd.ne'
    linear_combination (D-B)*el-(D-A)*em+P*r.e3
  by_cases ab : A=B
  · by_cases ml : m=l
    · right; left
      have pq : p=q := by
        have e := r.e0
        rw [ml,sub_self,mul_zero] at e
        exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right h.hb.ne')).resolve_right h.ha.ne')
      exact ⟨pq,ab,mul_left_cancel₀ hl.ne' (by rw [← eA,← ml,← eB,ab])⟩
    · have ed : D=A := by
        have e := r.e3
        rw [← ab] at e
        exact sub_eq_zero.mp ((mul_eq_zero.mp (show (m-l)*(D-A)=0 by linarith only [e])).resolve_left (sub_ne_zero.mpr ml))
      have pq : p ≠ q := by
        intro eq
        have e := r.e0
        rw [eq,sub_self,zero_mul,zero_mul] at e
        exact ml (sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hP.ne'))
      rw [← ab,ed] at eq1
      have hz : η=0 := (mul_eq_zero.mp (show ((p-q)*A)*η=0 by linarith only [eq1])).resolve_left
        (mul_ne_zero (sub_ne_zero.mpr pq) h.ha.ne')
      exact Or.inr (Or.inr ⟨h,r,hq,by rw [ed,← ab,hz]; ring⟩)
  right; right
  refine ⟨h,r,hq,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hp.ne' (sub_ne_zero.mpr ab))
  linear_combination -(A-η)*(D-A)*eq1+(D*(A-η)-A*B)*eq2

theorem get_k (h : Remaining p q A B C D E P l m η) :
    ∃ k t, 0 < k ∧ 0 ≤ t ∧ A=k*(1-t*p) ∧ B=k*(1-t*q) ∧
    D*(k-η)=A*B ∧ k*(A+B-η)=2*A*B := by
  have ha := h.ha
  have hb := h.hb
  have hp := h.hp
  have hd := h.hd
  obtain ⟨eA,ad,_⟩ := h.pos h.hpos
  have hA : 0 < A-η := eA.symm ▸ mul_pos h.hl h.hc
  have hB : 0 < B-η := h.e4.symm ▸ mul_pos h.hm h.he
  let k := 2*A*B/(A+B-η)
  have den : 0 < A+B-η := by linarith
  have hk : 0 < k := by unfold k; positivity
  have ke : k*(A+B-η)=2*A*B := div_mul_cancel₀ _ den.ne'
  have de : D*(k-η)=A*B := by
    apply mul_right_cancel₀ den.ne'
    linear_combination D*ke+h.key
  have ku : 0 < k-η := pos_of_mul_pos_right (de.symm ▸ mul_pos ha hb) hd.le
  have ka : (D-A)*(k-η)=(B-η)*(k-A) := by linear_combination de-ke
  have kb : (D-B)*(k-η)=(A-η)*(k-B) := by linear_combination de-ke
  have hka : 0 ≤ k-A := nonneg_of_mul_nonneg_right
    (ka ▸ mul_nonneg (sub_nonneg.mpr ad) ku.le) hB
  have el : p*D*(B-η)=P*(1-l) := by rw [h.e4,← h.e1]; ring
  have em : q*D*(A-η)=P*(1-m) := by rw [eA,← h.e2]; ring
  have eq : p*(B-η)*(D-B)=q*(A-η)*(D-A) := by
    apply mul_left_cancel₀ hd.ne'
    linear_combination (D-B)*el-(D-A)*em+P*h.e3
  have ratio : p*(k-B)=q*(k-A) := by
    apply mul_left_cancel₀ (mul_pos hA hB).ne'
    linear_combination (k-η)*eq-p*(B-η)*kb+q*(A-η)*ka
  let t := (k-A)/(p*k)
  have et : t*(p*k)=k-A := div_mul_cancel₀ _ (mul_pos hp hk).ne'
  refine ⟨k,t,hk,div_nonneg hka (mul_pos hp hk).le,by linarith only [et],?_,de,ke⟩
  apply mul_left_cancel₀ hp.ne'
  linear_combination q*et-ratio
end Persistent
