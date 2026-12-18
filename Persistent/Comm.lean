module
public import Persistent.Sparse
@[expose] public section
namespace Persistent
open Matrix Sniep5
local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ

structure Raw (p q a b c d e F G H I J u t v w : ℝ) : Prop where
  hf : 0 < F
  hg : 0 < G
  hi : 0 < I
  hu : 0 ≤ u
  hv : 0 ≤ v
  hw : 0 ≤ w
  ht : q*t=0
  c0 : F*p-F*q+H*e=I*c
  c1 : I*a=J*d
  c2 : F*e=H*q+J*b
  c3 : F*c=G*a+I*p
  c4 : G*d=H*b
  e0 : F*b=J*e+a*u
  e1 : F*a+b*t=G*c+b*u
  e2 : G*b+c*v=H*d+c*t
  e3 : H*c+d*w=I*e+d*v
  e4 : I*d=J*a+e*w

set_option maxHeartbeats 1100000 in
theorem raw {l x : Spec} {p q : ℝ} (r : Boundary l)
    (s : Pentagon l ![p,0,q,0,0] x) (hp : 0 < p) :
    ∃ F G H I J u t v w, Raw p q (x 0) (x 1) (x 2) (x 3) (x 4) F G H I J u t v w := by
  obtain ⟨Y,hn,hy,hc,hd⟩ := complementary_certificate s.nn (r.blocked _ s.nn s.hs)
  have pos := chord_pos r s hn hy hc hd
  have y0 : Y 0 0=0 := (mul_eq_zero.mp (hd 0 0)).resolve_left hp.ne'
  rw [cycle5_certificate_chords s.hw hy.1 hd] at hc
  have e (i j : Fin 5) := congrArg (fun M : Mat => M i j) hc
  have c0 := e 0 2
  have c1 := e 1 3
  have c2 := e 2 4
  have c3 := e 0 3
  have c4 := e 1 4
  have e0 := e 0 1
  have e1 := e 1 2
  have e2 := e 2 3
  have e3 := e 3 4
  have e4 := e 0 4
  simp [stdCycle5,cycle5,chordCycle5,Matrix.mul_apply,Fin.sum_univ_succ,
    y0,show -(1 : Fin 5) = 4 from rfl] at c0 c1 c2 c3 c4 e0 e1 e2 e3 e4
  refine ⟨Y 0 2,Y 1 3,Y 2 4,Y 3 0,Y 4 1,Y 1 1,Y 2 2,Y 3 3,Y 4 4,pos 0,pos 1,
    pos 3,hy.2 _ _,hy.2 _ _,hy.2 _ _,hd 2 2,?_ ,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals linarith only [c0,c1,c2,c3,c4,e0,e1,e2,e3,e4]

structure Comm (p q A B C D E P l m η : ℝ) : Prop where
  hl : 0 < l
  hm : 0 < m
  hη : 0 ≤ η
  e0 : (p-q)*A*B=P*(m-l)
  e1 : p*m*D*E=P*(1-l)
  e2 : q*l*C*D=P*(1-m)
  e3 : (1-l)*(D-B)=(1-m)*(D-A)
  e4 : B-η=m*E
  pos : 0 < q → A-η=l*C ∧ A ≤ D ∧ B ≤ D

set_option maxHeartbeats 1700000 in
theorem normalize_comm {p q a b c d e F G H I J u t v w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (r : Raw p q a b c d e F G H I J u t v w) :
    ∃ l m η, Comm p q (a^2) (b^2) (c^2) (d^2) (e^2) (a*b*c*d*e) l m η := by
  let α := F/(a*b)
  have hf := r.hf
  have hg := r.hg
  have hi := r.hi
  have hα : 0 < α := by unfold α; positivity
  let l := G/(α*b*c)
  let m := I/(α*d*e)
  let η := u/α
  have hl : 0 < l := by unfold l; positivity
  have hm : 0 < m := by unfold m; positivity
  have eF : F=α*a*b := by rw [mul_assoc]; exact (div_mul_cancel₀ _ (by positivity : a*b ≠ 0)).symm
  have eG : G=l*(α*b*c) := (div_mul_cancel₀ _ (by positivity : α*b*c ≠ 0)).symm
  have eI : I=m*(α*d*e) := (div_mul_cancel₀ _ (by positivity : α*d*e ≠ 0)).symm
  have eH : H=l*α*c*d := by
    apply mul_right_cancel₀ hb.ne'
    linear_combination -r.c4+d*eG
  have eJ : J=m*α*e*a := by
    apply mul_right_cancel₀ hd.ne'
    linear_combination -r.c1+a*eI
  have eu : u=η*α := (div_mul_cancel₀ _ hα.ne').symm
  obtain ⟨_,_,_,hu,hv,hw,ht,c0,_,c2,c3,_,e0,e1,e2,e3,e4⟩ := r
  rw [eF,eH,eI] at c0
  rw [eF,eH,eJ] at c2
  rw [eF,eG,eI] at c3
  rw [eF,eJ,eu] at e0
  rw [eF,eG,eu] at e1
  rw [eG,eH] at e2
  rw [eH,eI] at e3
  rw [eI,eJ] at e4
  have u0 : b^2-η=m*e^2 := by
    apply mul_left_cancel₀ (mul_pos hα ha).ne'
    linear_combination e0
  have u1 : α*(a^2-η-l*c^2) = -t := by
    apply mul_left_cancel₀ hb.ne'
    linear_combination e1
  have u2 : α*l*(d^2-b^2)=v-t := by
    apply mul_left_cancel₀ hc.ne'
    linear_combination -e2
  have u3 : α*(m*e^2-l*c^2)=w-v := by
    apply mul_left_cancel₀ hd.ne'
    linear_combination -e3
  have u4 : α*m*(d^2-a^2)=w := by
    apply mul_left_cancel₀ he.ne'
    linear_combination e4
  refine ⟨l,m,η,hl,hm,div_nonneg hu hα.le,?_,?_,?_,?_,u0,?_⟩
  · apply mul_left_cancel₀ hα.ne'
    linear_combination a*b*c0
  · apply mul_left_cancel₀ hα.ne'
    linear_combination -d*e*c3
  · apply mul_left_cancel₀ hα.ne'
    linear_combination -c*d*c2
  · apply mul_left_cancel₀ hα.ne'
    linarith only [u1,u2,u3,u4,congrArg (fun k => α*k) u0]
  · intro hq
    have ht' := (mul_eq_zero.mp ht).resolve_left hq.ne'
    refine ⟨?_,sub_nonneg.mp (nonneg_of_mul_nonneg_right (u4.symm ▸ hw) (mul_pos hα hm)),
      sub_nonneg.mp (nonneg_of_mul_nonneg_right ?_ (mul_pos hα hl))⟩
    · apply mul_left_cancel₀ hα.ne'; linarith only [u1,ht']
    · linarith only [u2,ht',hv]
end Persistent
