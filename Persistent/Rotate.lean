module
public import Persistent.JetMatrix
public section
namespace Persistent
open Matrix Sniep5
local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ
variable {l d w : Spec}

theorem equal_y (b : Boundary l) (s : Pentagon l d w) (ha : 0 < d 0)
    (hb : 0 < d 1) (he : d 2=d 4) : w 1=w 4 := by
  obtain ⟨Y,hn,hy,co,hp⟩ := complementary_certificate s.nn (b.blocked _ s.nn s.hs)
  have pos := chord_pos b s hn hy co hp
  have y0 : Y 0 0=0 := (mul_eq_zero.mp (hp 0 0)).resolve_left ha.ne'
  have y1 : Y 1 1=0 := (mul_eq_zero.mp (hp 1 1)).resolve_left hb.ne'
  rw [cycle5_certificate_chords s.hw hy.1 hp] at co
  have e (i j : Fin 5) := congrArg (fun U : Mat => U i j) co
  have e1 := e 0 1
  have e2 := e 2 4
  simp [stdCycle5,cycle5,chordCycle5,Matrix.mul_apply,Fin.sum_univ_succ,
    y0,y1,he,show -(1 : Fin 5) = 4 from rfl] at e1 e2
  apply mul_left_cancel₀ (show 0 < Y 0 2+Y 4 1 from add_pos (pos 0) (pos 4)).ne'
  linarith only [e1,e2]

theorem angle (a b x v w : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hv : 0 < v) (hw : 0 < w) (hs : a*b<x^2) :
    ∃ t : ℝ, 0 ≤ t ∧ 0 < x-t*b ∧ 0 ≤ a-2*t*x+t^2*b ∧ 0 ≤ v-t*w ∧
      (a-2*t*x+t^2*b=0 ∨ v-t*w=0) := by
  let f (t : ℝ) := a-2*t*x+t^2*b
  let m := min (a/x) (v/w)
  have hm : 0 ≤ m := le_min (by positivity) (by positivity)
  have good (t : ℝ) (h : t ≤ m) : 0 < x-t*b ∧ 0 ≤ v-t*w := by
    have u := (le_div_iff₀ hx).mp (h.trans (min_le_left _ _))
    have k := (le_div_iff₀ hw).mp (h.trans (min_le_right _ _))
    refine ⟨pos_of_mul_pos_left ?_ hx.le,by linarith⟩
    linarith only [hs,mul_le_mul_of_nonneg_right u hb.le]
  rcases le_or_gt (f m) 0 with lo|lo
  · obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' hm (f:=f) (by unfold f; fun_prop)
      (show (0:ℝ) ∈ Set.Icc (f m) (f 0) from ⟨lo,by simp [f,ha.le]⟩)
    exact ⟨t,ht.1,(good t ht.2).1,eq.ge,(good t ht.2).2,Or.inl eq⟩
  · refine ⟨m,hm,(good m le_rfl).1,lo.le,(good m le_rfl).2,Or.inr ?_⟩
    rcases min_choice (a/x) (v/w) with h|h
    · have e : m*x=a := by rw [show m=a/x from h]; exact div_mul_cancel₀ _ hx.ne'
      unfold f at lo
      linarith only [lo,e,mul_nonneg hm (good m le_rfl).1.le]
    · rw [show m=v/w from h,div_mul_cancel₀ _ hw.ne',sub_self]

set_option maxHeartbeats 1700000 in
theorem rotate_eq (a b d μ x y w v t c : ℝ) (hc : c^2*(1+t^2)=1) :
    (cycle5 (μ+c^2*(a-2*t*x+t^2*b)) (μ+c^2*(b+2*t*x+t^2*a)) μ d μ
      (c^2*(x*(1-t^2)+t*(a-b))) y (c*(w+t*v)) (c*(v-t*w)) y).charpoly =
    (cycle5 (μ+a) (μ+b) μ d μ x y w v y).charpoly := by
  let Q : Mat := !![c,c*t,0,0,0; -c*t,c,0,0,0; 0,0,c,0,-c*t; 0,0,0,1,0; 0,0,c*t,0,c]
  have hQ : Qᵀ*Q=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.mul_apply,Fin.sum_univ_succ] <;>
      linarith only [hc]
  refine Eq.trans ?_ (charpoly_orthogonal_conj Q _ hQ)
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Q,cycle5,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    linarith only [congrArg (fun u => μ*u) hc,congrArg (fun u => y*u) hc]

set_option maxHeartbeats 1200000 in
theorem rotate_pair (b : Boundary l) (s : Pentagon l d w) {μ : ℝ}
    (hμ : 0 ≤ μ) (ha : μ < d 0) (hb : μ < d 1) (h2 : d 2=μ) (h4 : d 4=μ) :
    ∃ u w', μ < u ∧ Pentagon l ![μ,u,μ,d 3,μ] w' := by
  have eq := equal_y b s (hμ.trans_lt ha) (hμ.trans_lt hb) (h2.trans h4.symm)
  let a := d 0-μ
  let k := d 1-μ
  have pa : 0 < a := sub_pos.mpr ha
  have pk : 0 < k := sub_pos.mpr hb
  obtain ⟨t,ht,hx,hf,hv,hz⟩ := angle a k (w 0) (w 3) (w 2) pa pk (s.hw 0) (s.hw 3)
    (s.hw 2) (adjacent_bound b s hμ ha.le hb.le)
  let c := (Real.sqrt (1+t^2))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have unit : c^2*(1+t^2)=1 := by
    unfold c
    rw [inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  let u := μ+c^2*(k+2*t*w 0+t^2*a)
  let p := μ+c^2*(a-2*t*w 0+t^2*k)
  let x := c^2*(w 0*(1-t^2)+t*(a-k))
  let y := c*(w 2+t*w 3)
  let z := c*(w 3-t*w 2)
  have pu : μ < u := by unfold u; have := s.hw 0; exact lt_add_of_pos_right _ (by positivity)
  have pp : 0 ≤ p := by unfold p; positivity
  have px : 0 < x := by
    apply mul_pos (pow_pos hc _)
    linarith only [mul_nonneg ht hf,mul_pos (show 0 < 1+t^2 by positivity) hx]
  have py : 0 < y := by unfold y; have := s.hw 2; have := s.hw 3; positivity
  have pz : 0 ≤ z := mul_nonneg hc.le hv
  let M := cycle5 p u μ (d 3) μ x (w 1) y z (w 1)
  have hs : HasSpectrum5 M l := by
    refine Eq.trans (rotate_eq a k (d 3) μ (w 0) (w 1) (w 2) (w 3) t c unit) ?_
    have e := s.hs
    unfold HasSpectrum5 stdCycle5 at e
    rw [h2,h4,← eq] at e
    rwa [show μ+a=d 0 by unfold a; ring,show μ+k=d 1 by unfold k; ring]
  have nz : 0 < z := by
    have hn : IsSymmNonneg5 M := by
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;> first | exact pp | exact (hμ.trans pu.le) | exact hμ | exact s.hd 3 | exact px.le | exact (s.hw 1).le | exact py.le | exact pz | exact le_rfl
    obtain ⟨i,hi,hj,hh⟩ := b.off hn hs 3 2
    fin_cases i <;> simp [M,cycle5] at hi hj hh
    exact hh
  have ep : p=μ := by
    rcases hz with h|h
    · unfold p; rw [h]; ring
    · unfold z at nz; rw [h,mul_zero] at nz; exact (lt_irrefl _ nz).elim
  refine ⟨u,![x,w 1,y,z,w 1],pu,?_,?_,?_⟩
  · intro i; fin_cases i <;> first | exact hμ | exact hμ.trans pu.le | exact s.hd 3
  · intro i; fin_cases i <;> first | exact px | exact s.hw 1 | exact py | exact nz
  · unfold M at hs; rw [ep] at hs; exact hs
end Persistent
