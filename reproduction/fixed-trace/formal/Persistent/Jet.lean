module
public import Persistent.EdgeBounds
@[expose] public section
namespace Persistent
open Matrix Sniep5
local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ

def skew (t g q : ℝ) : Mat :=
  !![0,-t,0,1,0; t,0,q,-g,0; 0,-q,0,0,0; -1,g,0,0,0; 0,0,0,0,0]

theorem skew_ok (t g q : ℝ) : IsSkew5 (skew t g q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew]

structure Relations (a b x y w v z F A B C : ℝ) : Prop where
  hF : 0 < F
  hA : 0 < A
  hB : 0 < B
  hC : 0 < C
  e1 : B*w=x*F
  e2 : C*z=y*F
  e3 : F*w=a*A+B*x
  e4 : C*v=A*x+B*b

structure Jet (a b x y w v z g t q : ℝ) : Prop where
  hg : 0 < g
  ht : 0 < t
  hq : 0 < q
  eg : g*x=a
  et : t*z=g*v
  eq : q*w=x-g*b
  ez : w=x*q+t*y

variable {a b c x y w v z F A B C g t q : ℝ}
theorem choose_jet (ha : 0 < a) (hx : 0 < x) (hw : 0 < w) (hv : 0 < v) (hz : 0 < z)
    (h : a*b<x^2) (r : Relations a b x y w v z F A B C) :
    ∃ g t q, Jet a b x y w v z g t q := by
  let g := a/x
  let t := g*v/z
  let q := (x-g*b)/w
  have hg : 0 < g := by unfold g; positivity
  have ht : 0 < t := by unfold t; positivity
  have eg : g*x=a := div_mul_cancel₀ _ hx.ne'
  have et : t*z=g*v := div_mul_cancel₀ _ hz.ne'
  have eq : q*w=x-g*b := div_mul_cancel₀ _ hw.ne'
  have hq : 0 < q := by
    apply pos_of_mul_pos_left _ hw.le
    rw [eq]
    apply pos_of_mul_pos_left _ hx.le
    linarith only [h,congrArg (fun u => u*b) eg]
  refine ⟨g,t,q,hg,ht,hq,eg,et,eq,?_⟩
  apply mul_left_cancel₀ r.hF.ne'
  linear_combination r.e3 - A*eg - g*r.e4 - C*et + t*r.e2 + q*r.e1 - B*eq

set_option maxHeartbeats 1200000 in
theorem jet_sign (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hcy : c < y)
    (hx : 0 < x) (hw : 0 < w) (hv : 0 < v) (hz : 0 < z)
    (r : Relations a b x y w v z F A B C) (j : Jet a b x y w v z g t q) :
    0 < t*(A*(3*x+(2*a-b)*g)+2*(a+b)*B+(2*b-a-c)*q*F)+g*y*(3*B*q+2*F) := by
  obtain ⟨hF,hA,hB,hC,e1,e2,e3,e4⟩ := r
  obtain ⟨hg,ht,hq,eg,et,eq,ez⟩ := j
  have hy := hc.trans_lt hcy
  have hxw : x < w := by
    by_contra! h
    have h' : F ≤ B := le_of_mul_le_mul_right (by linarith only [e1,mul_le_mul_of_nonneg_right h hB.le]) hx
    linarith only [e3,mul_le_mul_of_nonneg_right h' hw.le,
      mul_le_mul_of_nonneg_left h hB.le,mul_pos ha hA]
  have hBF : B < F := lt_of_mul_lt_mul_right (by linarith only [e1,mul_lt_mul_of_pos_left hxw hB]) hx.le
  have hqB : q*F ≤ B := by
    apply le_of_mul_le_mul_right _ hw
    linarith only [e1,congrArg (fun k => k*F) eq,show 0 ≤ g*b*F by positivity]
  have h1 : 2*C*v-c*q*F ≤ A*(3*x+(2*a-b)*g)+2*(a+b)*B+(2*b-a-c)*q*F := by
    have hgb : b*g < x := by linarith only [eq,mul_pos hq hw]
    linarith only [e4,mul_pos hA (show 0 < x+(2*a-b)*g by nlinarith),
      mul_le_mul_of_nonneg_left hqB ha.le,mul_pos ha hB,show 0 ≤ b*q*F by positivity]
  have h2 : t*(c*q*F)<2*t*C*v+2*g*y*F := by
    have lo : c*(q*F) < y*F := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hqB.trans hBF.le) hc) (mul_lt_mul_of_pos_right hcy hF)
    have mid : t*y*F ≤ 2*t*C*v+2*g*y*F := by
      apply le_of_mul_le_mul_right _ (mul_pos hv hz)
      have pos := mul_nonneg (show 0 ≤ t*y*F by positivity)
        (show 0 ≤ 2*v^2+2*z^2-v*z by nlinarith [sq_nonneg (v-z)])
      linarith only [pos,congrArg (fun u => t*v^2*u) e2,congrArg (fun u => y*F*z*u) et]
    exact lt_of_lt_of_le (by linarith only [mul_lt_mul_of_pos_left lo ht]) mid
  linarith only [h2,mul_le_mul_of_nonneg_left h1 ht.le,show 0 ≤ g*y*B*q by positivity]
end Persistent
