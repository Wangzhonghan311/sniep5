module
public import Persistent.JetMatrix
@[expose] public section
namespace Persistent
open Matrix Sniep5
local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ
variable {l d w : Spec}

theorem equal_w (b : Boundary l) (s : Pentagon l d w) (h : ∀ i, 0 < d i)
    (e : d 0=d 3) : w 0=w 2 := by
  obtain ⟨Y,hn,hy,co,hp⟩ := complementary_certificate s.nn (b.blocked _ s.nn s.hs)
  have r := relations b s (h 0) (h 1) (h 2) hn hy co hp
  have a := r.e3
  rw [e,sub_self,zero_mul,zero_add] at a
  apply mul_left_cancel₀ (add_pos r.hF r.hB).ne'
  linarith only [a,r.e1]

def flatSkew : Mat :=
  !![0,-1,0,1,0; 1,0,1,0,0; 0,-1,0,0,1; -1,0,0,0,0; 0,0,-1,0,0]

set_option maxHeartbeats 1800000 in
theorem flat_impossible (b : Boundary l) (s : Pentagon l d w)
    (h : ∀ i, 0 < d i) (e : ∀ i, d i=d 0) : False := by
  have E (i : Fin 5) : w i=w (i+2) := by
    have H := equal_w b (s.rot i) (fun _ => h _) ((e _).trans (e _).symm)
    simpa [rotation5] using H
  have e2 : w 2=w 0 := (E 0).symm
  have e4 : w 4=w 0 := (E 2).symm.trans e2
  have e1 : w 1=w 0 := (E 4).symm.trans e4
  have e3 : w 3=w 0 := E 3
  have hx := s.hw 0
  have hk : IsSkew5 flatSkew := by ext i j; fin_cases i <;> fin_cases j <;> simp [flatSkew]
  apply b.blocked _ s.nn s.hs
  apply simultaneous_second s.nn hk
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stdCycle5,cycle5,flatSkew,e 1,e 2,e 3,e 4,e1,e2,e3,e4,hx.ne',(h 0).ne']
  intro Y hn hy hc hp
  have pos := chord_pos b s hn hy hc hp
  have yz (i : Fin 5) : Y i i=0 := by
    apply (mul_eq_zero.mp (hp i i)).resolve_left
    fin_cases i <;> exact (h _).ne'
  rw [cycle5_certificate_chords s.hw hy.1 hp]
  simp [trace,diag,stdCycle5,cycle5,flatSkew,chordCycle5,Matrix.mul_apply,Fin.sum_univ_succ,
    yz,show -(1 : Fin 5) = 4 from rfl,e 1,e 2,e 3,e 4,e1,e2,e3,e4]
  have pp : 0 < w 0*(4*Y 3 0+2*Y 1 3+2*Y 4 1+4*Y 0 2+4*Y 2 4) := by
    have h0 : 0 < Y 0 2 := pos 0
    have h1 : 0 < Y 1 3 := pos 1
    have h2 : 0 < Y 2 4 := pos 2
    have h3 : 0 < Y 3 0 := pos 3
    have h4 : 0 < Y 4 1 := pos 4
    positivity
  linarith only [pp]
end Persistent
