module
public import Persistent.Minimum
public import Persistent.Reflection
public section
namespace Persistent
open Sniep5 Sniep5.BranchR Polynomial
private theorem matrix_of_assignment (R s u t w f j : ℝ) (hf : f+2*j=1)
    (hj : 0 ≤ j) (hf0 : 0 ≤ f) (ht : t ≤ R) (hw : w ≤ R)
    (hs : 1 < s) (hu : 1 < u) (hst : s < t) (hsw : s < w)
    (hut : u < t) (he : R+s+u-t-w=1)
    (eq : let v := t-s+j
          let y := s*t-j*v
          let x := f*(j+v)+j*v-y-R*u+(R+u)*w
          f*(j*v-y)-v*x+R*u*w=0) :
    ∃ M : Matrix (Fin 5) (Fin 5) ℝ, M.IsSymm ∧ (∀ i j, 0 ≤ M i j) ∧
      M.charpoly = (X-C R)*(X-C s)*(X-C u)*(X+C t)*(X+C w) := by
  let v := t-s+j
  let y := s*t-j*v
  let x := f*(j+v)+j*v-y-R*u+(R+u)*w
  change f*(j*v-y)-v*x+R*u*w=0 at eq
  have hv : 0 < v := by unfold v; linarith
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hw0 : 0 < w := by linarith
  have hR0 : 0 < R := by linarith
  have hlarge : f*s*t < R*u*w := by
    calc
      f*s*t ≤ 1*s*t := by gcongr; linarith
      _ < 1*w*t := by gcongr
      _ ≤ u*w*R := by gcongr
      _ = R*u*w := by ring
  have hx : 0 < x := by
    apply pos_of_mul_pos_right _ hv.le
    unfold y at eq
    linarith [show 0 ≤ f*j*v by positivity]
  have ex : Y R s u t w 1 j + Ar s t j * j = x := by
    unfold Y Ar x y v
    rw [show f=1-2*j by linarith]
    ring
  have hF : F R s u t w 1 j j = 0 := by
    rw [show F R s u t w 1 j j = f*(j*v-y)-v*x+R*u*w by
      unfold F Y Ar x y v
      rw [show f=1-2*j by linarith]
      ring]
    exact eq
  obtain ⟨_,_,_,_,_,hm,hn,hc⟩ := branchR_sufficiency R s u t w 1 j j he.symm
    (by linarith) (by linarith) hs hu (by norm_num) ht0 hw0 hw ht hj (by linarith)
    hj le_rfl (ex.symm ▸ hx) hF
  exact ⟨_,hm,hn,hc⟩

set_option maxHeartbeats 1200000 in
theorem reflection_realizes (U b c d R : ℝ) (hu : U=c+d-b+1) (hb : 1 < b)
    (hc : c ≤ d) (hd : d ≤ R) (hr : b ≤ U-R) (h : R ∈ candidates U b c d) :
    Realizable (along U b c d R) := by
  obtain ⟨⟨i,k,l⟩,eq⟩ := h
  let f : ℝ := if i then 1 else 0
  let j := (1-f)/2
  have hf : f+2*j=1 := by unfold j; ring
  have hj : 0 ≤ j := by unfold j f; split <;> norm_num
  have hf0 : 0 ≤ f := by unfold f; split <;> norm_num
  let s := if k then U-R else b
  let u := if k then b else U-R
  let t := if l then c else d
  let w := if l then d else c
  have ranges : t ≤ R ∧ w ≤ R ∧ 1 < s ∧ 1 < u ∧ s < t ∧ s < w ∧ u < t ∧ R+s+u-t-w=1 := by
    unfold s u t w
    split_ifs <;> repeat' first | constructor | linarith
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := ranges
  obtain ⟨M,hm,hn,hs⟩ := matrix_of_assignment R s u t w f j hf hj hf0 h1 h2 h3 h4 h5 h6 h7 h8 eq
  refine ⟨M,hm,hn,?_⟩
  rw [hs]
  unfold s u t w
  cases k <;> cases l <;> simp [along,Fin.prod_univ_succ] <;> ring
end Persistent
