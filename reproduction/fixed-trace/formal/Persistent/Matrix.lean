module
public import Persistent.Chart
public import Persistent.Minimum
public import Sniep5.BranchCSufficiency
public section
namespace Persistent
open Sniep5 Polynomial

set_option maxHeartbeats 1000000 in
theorem edge_matrix {K J L N p q A B C D E P : ℝ} (h : Edges K J L N p q A B C D E P) :
    ∃ M : Matrix (Fin 5) (Fin 5) ℝ, M.IsSymm ∧ (∀ i j, 0 ≤ M i j) ∧
    M.charpoly=X^5-Polynomial.C 1*X^4+Polynomial.C (-K)*X^3-Polynomial.C (-J)*X^2+
      Polynomial.C L*X-Polynomial.C N := by
  obtain ⟨hp,hq,pq,ha,hb,hc,hd,he,hP,pr,eK,eJ,eL,eN⟩ := h
  refine ⟨cycle5 p 0 0 q 0 (Real.sqrt E) (Real.sqrt D) (Real.sqrt C) (Real.sqrt B)
    (Real.sqrt A),?_,?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> simp [cycle5,hp.le,hq.le,Real.sqrt_nonneg]
  have ew : Real.sqrt E*Real.sqrt D*Real.sqrt C*Real.sqrt B*Real.sqrt A=P := by
    have sq : (Real.sqrt E*Real.sqrt D*Real.sqrt C*Real.sqrt B*Real.sqrt A)^2=P^2 := by
      simp only [mul_pow, Real.sq_sqrt he.le,Real.sq_sqrt hd.le,Real.sq_sqrt hc.le,
        Real.sq_sqrt hb.le,Real.sq_sqrt ha.le, pr]
      ring
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_right (by
      have h0 : 0 < Real.sqrt E*Real.sqrt D*Real.sqrt C*Real.sqrt B*Real.sqrt A := by positivity
      linarith)
  rw [charpoly_cycle5 _ _ _ _ _ _ _ he.le hd.le hc.le hb.le ha.le,ew,pq,eK,eJ,eL,eN]
  simp only [map_add,map_mul,map_sub,map_neg,map_one,map_ofNat]
  ring

set_option maxHeartbeats 1200000 in
theorem edges_realize (U b c d R H : ℝ) (hu : U=c+d-b+1) (hh : H=R*(U-R))
    {p q A B C D E P : ℝ}
    (h : Edges (U*(U-1)-(c*d-b*(c+d))-H) ((U-1)*H-U*(c*d-b*(c+d))-b*c*d)
     (U*(b*c*d)+(c*d-b*(c+d))*H) (b*c*d*H) p q A B C D E P) :
    Realizable (along U b c d R) := by
  obtain ⟨M,hm,hn,he⟩ := edge_matrix h
  refine ⟨M,hm,hn,?_⟩
  rw [he,hh,hu]
  simp [along,Fin.prod_univ_succ]
  ring

theorem pair_realizes (r a b c d z H : ℝ) (hu : r+a=c+d-b+1) (hd : d ≤ r)
    (h : pair r a b c d z H) :
    ∃ R ∈ Set.Icc d r, Realizable (along (r+a) b c d R) := by
  let U := r+a
  let Q := c*d-b*(c+d)
  let C := b*c*d
  let K := U*(U-1)-Q-H
  let J := (U-1)*H-U*Q-C
  let L := U*C+Q*H
  let N := C*H
  let s := 6*z-2
  let D₀ := -4*z^3+3*z^2+2*K*z-J
  let n₀ := -z^2+2*z+2*K-3*J
  let B := s*(z^2-z)+n₀
  let W := (D₀+B)/2
  let Z := 2*W*(2*D₀+s*z^2)-2*n₀*D₀-L*s^2
  let Y := (W+D₀)*Z-2*W*D₀*B
  have hz := h.1
  have hlo := h.2.1
  have hhi := h.2.2.1
  have iv := intermediate_value_Icc' hd (f := fun R => R*(r+a-R)) (by fun_prop)
  obtain ⟨R,hi,eq⟩ := iv (show H ∈ Set.Icc (r*(r+a-r)) (d*(r+a-d)) from
    ⟨by simpa using hlo,hhi⟩)
  have mh := h.2.2.2
  have hh := mh.2.2
  have inv := inverse K J L N z s D₀ n₀ B W Z Y (by unfold s; linarith only [hz])
    rfl rfl rfl rfl rfl rfl rfl mh.1 mh.2.1 hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1
    hh.2.2.2.2.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2
  obtain ⟨n,D,u,k,t,hc⟩ := inv
  obtain ⟨p,q,A,B',C',E,P,ed⟩ := reconstruct hz hc
  exact ⟨R,hi,edges_realize U b c d R H hu eq.symm ed⟩
end Persistent
