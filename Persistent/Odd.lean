module
public import Persistent.Minimum
public section
namespace Persistent
open Matrix Polynomial Sniep5
-- Two-block spectral identities and assignment argument adapted from a44fc8d.
private def oddEval (v e x s : ℝ) := (s-v)*(s-e)-x^2
private def evenEval (v e h x y s : ℝ) := (s-h)*oddEval v e x s-2*y^2*(s-v)

/-- The larger root of a coupled symmetric two-by-two block exceeds both diagonal entries. -/
private theorem odd_roots (v e x : ℝ) (hx : 0 < x) :
    ∃ lo hi : ℝ, lo < e ∧ e < hi ∧ v < hi ∧
      ∀ s, oddEval v e x s = (s-lo)*(s-hi) := by
  let D := Real.sqrt ((v-e)^2+4*x^2)
  have hsq : D^2=(v-e)^2+4*x^2 := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ D := Real.sqrt_nonneg _
  have ⟨hl,hr⟩ := abs_lt_of_sq_lt_sq' (a := v-e) (b := D) (by nlinarith [sq_pos_of_pos hx]) hn
  refine ⟨(v+e-D)/2,(v+e+D)/2,by linarith,by linarith,by linarith,?_⟩
  intro s
  unfold oddEval
  linear_combination hsq/4

private theorem reflection_eval {g e h x y z : ℝ} {lam : Spec5}
    (hs : HasSpectrum5 (reflect5 g e h x y z) lam) (s : ℝ) :
    oddEval (g-z) e x s * evenEval (g+z) e h x y s = ∏ i, (s-lam i) := by
  have eq := congrArg (Polynomial.eval s) hs
  rw [reflect5_charpoly_blocks,oddBlock,evenBlock,symmetric2_charpoly,tridiagonal3_charpoly] at eq
  simp only [spectrumPolynomial,eval_prod,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,
    mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at eq
  dsimp [oddEval,evenEval]
  linear_combination eq

private theorem cancel_odd_pair {g e h x y z lo hi rho beta k : ℝ}
    (hf : ∀ s, (s-lo)*(s-hi)*evenEval (g+z) e h x y s =
      (s-lo)*(s-hi)*((s-rho)*(s-beta)*(s+k))) :
    ∀ s, evenEval (g+z) e h x y s = (s-rho)*(s-beta)*(s+k) := by
  let O : ℝ[X] := (X-C lo)*(X-C hi)
  let P : ℝ[X] := (X-C h)*((X-C (g+z))*(X-C e)-C (x^2))-C (2*y^2)*(X-C (g+z))
  let Q : ℝ[X] := (X-C rho)*(X-C beta)*(X+C k)
  have hp : O*P=O*Q := by
    apply Polynomial.funext
    intro s
    simpa only [O,P,Q,evenEval,oddEval,eval_mul,eval_add,eval_sub,eval_X,eval_C] using hf s
  have hO : O ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  intro s
  simpa only [P,Q,evenEval,oddEval,eval_mul,eval_add,eval_sub,eval_X,eval_C] using
    congrArg (Polynomial.eval s) (mul_left_cancel₀ hO hp)


private theorem root_assign {g e h x y z : ℝ} {lam : Spec5} (he : 0 ≤ e)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs' : HasSpectrum5 (reflect5 g e h x y z) lam)
    (ho : IsOrdered5 lam) (hp : PerronCondition lam) (hl : StrictLowTrace lam)
    (he' : e ≤ trace5 lam) :
    ∃ lo hi, (hi=lam 1 ∨ hi=lam 2) ∧ (lo=lam 3 ∨ lo=lam 4) ∧
    ∀ s, oddEval (g-z) e x s = (s-lo)*(s-hi) := by
  obtain ⟨h10,h21,h32,h43⟩ := ho
  obtain ⟨_,hper⟩ := hp
  obtain ⟨ht0,ht2⟩ := hl
  obtain ⟨htop,_,hn3,hn4⟩ := strict_low_trace_signs _ _ _ _ _ _ h10 h21 h32 h43
    (trace5_eq lam) (by linarith) ht2 ht0
  obtain ⟨lo,hi,hlo,hhi,_,ho⟩ := odd_roots (g-z) e x hx
  have root (s : ℝ) (hs0 : s=lo ∨ s=hi) : ∃ i, s=lam i := by
    have eq := reflection_eval hs' s
    rw [ho] at eq
    rcases hs0 with rfl | rfl <;> simp only [sub_self,zero_mul,mul_zero] at eq <;>
      obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp eq.symm <;> exact ⟨i,sub_eq_zero.mp hi⟩
  have top : hi < lam 0 := by
    obtain ⟨l,v,hle,_,hgv,hv⟩ := odd_roots (g+z) e x hx
    have neg : oddEval (g+z) e x hi < 0 := by
      have oh := ho hi
      simp only [sub_self,mul_zero] at oh
      unfold oddEval at *
      nlinarith only [oh,mul_pos hz (sub_pos.mpr hhi)]
    rw [hv] at neg
    have hiv : hi < v := by
      by_contra! hn
      exact neg.not_ge (mul_nonneg (by linarith) (sub_nonneg.mpr hn))
    have evneg : evenEval (g+z) e h x y v < 0 := by
      unfold evenEval
      rw [hv]
      simp only [sub_self,mul_zero,zero_sub,neg_lt_zero]
      exact mul_pos (by positivity) (sub_pos.mpr hgv)
    have prodneg := mul_neg_of_pos_of_neg (mul_pos (by linarith : 0<v-lo) (sub_pos.mpr hiv)) evneg
    rw [← ho,reflection_eval hs'] at prodneg
    by_contra! hn
    apply prodneg.not_ge
    apply Finset.prod_nonneg
    intro i _
    fin_cases i <;> dsimp <;> linarith
  obtain ⟨i,hi'⟩ := root hi (Or.inr rfl)
  obtain ⟨j,lo'⟩ := root lo (Or.inl rfl)
  have hiCases : hi=lam 1 ∨ hi=lam 2 := by fin_cases i <;> dsimp at hi' <;> first | exact Or.inl hi' | exact Or.inr hi' | exfalso; linarith
  have loCases : lo=lam 3 ∨ lo=lam 4 := by fin_cases j <;> dsimp at lo' <;> first | exact Or.inl lo' | exact Or.inr lo' | exfalso; linarith
  exact ⟨lo,hi,hiCases,loCases,ho⟩

private theorem recover_eq {f j x y z R s u t v : ℝ}
    (ho : ∀ k, oddEval (0-z) j x k=(k- -t)*(k-s))
    (he : ∀ k, evenEval (0+z) j f x y k=(k-R)*(k-u)*(k+v)) :
    let w := t-s+j
    let Y := s*t-j*w
    let X := f*(j+w)+j*w-Y-R*u+(R+u)*v
    f*(j*w-Y)-w*X+R*u*v=0 := by
  have o0 := ho 0
  have o1 := ho 1
  have ev0 := he 0
  have ev1 := he 1
  have ev2 := he (-1)
  simp only [evenEval,oddEval] at o0 o1 ev0 ev1 ev2
  have hz : z=t-s+j := by linear_combination o1-o0
  have hx : x^2=s*t-j*z := by linear_combination -o0
  dsimp only
  rw [← hz,← hx]
  linear_combination -ev0 - z*(ev1-ev2)/2

set_option maxHeartbeats 1200000 in
theorem reflection_needed {U b c d R f j x y z : ℝ}
    (hf : f=1 ∨ f=0) (hj : j=(1-f)/2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : HasSpectrum5 (reflect5 0 j f x y z) (along U b c d R))
    (ho : IsOrdered5 (along U b c d R)) (hl : StrictLowTrace (along U b c d R)) :
    R ∈ candidates U b c d := by
  have hp := RealizableSpec5.perron (lam:=along U b c d R)
    ⟨_,⟨reflect5_isSymm ..,reflect5_nonneg _ _ _ _ _ _ le_rfl
      (by rcases hf with h|h <;> linarith) (by rcases hf with h|h <;> linarith)
      hx.le hy.le hz.le⟩,hs⟩ ho
  have ht : trace5 (along U b c d R)=2*j+f := by
    rw [← hs.trace_eq]
    simp [trace,diag,reflect5,cycle5,Fin.sum_univ_succ]
    ring
  obtain ⟨lo,hi,hpos,hneg,odd⟩ := root_assign (by rcases hf with h|h <;> linarith)
    hx hy hz hs ho hp hl (by rcases hf with h|h <;> linarith)
  change hi=U-R ∨ hi=b at hpos
  change lo= -c ∨ lo= -d at hneg
  obtain ⟨i,fi⟩ : ∃ i : Bool, (if i then (1:ℝ) else 0)=f := by
    rcases hf with h|h
    · exact ⟨true,h.symm⟩
    · exact ⟨false,h.symm⟩
  obtain ⟨k,hk⟩ : ∃ k : Bool, hi=if k then U-R else b := by
    rcases hpos with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨m,hm⟩ : ∃ m : Bool, lo= -(if m then c else d) := by
    rcases hneg with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  refine ⟨(i,k,m),?_⟩
  dsimp only [eq14]
  rw [fi,← hj]
  rw [hk,hm] at odd
  apply recover_eq (x:=x) (y:=y) (z:=z) odd
  apply cancel_odd_pair (lo:= -(if m then c else d)) (hi:=if k then U-R else b)
  intro r
  rw [← odd,reflection_eval hs,odd]
  cases k <;> cases m <;> simp [along,Fin.prod_univ_succ] <;> ring
end Persistent
