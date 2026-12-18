module
public import Persistent.Jet
public section
namespace Persistent
open Matrix Sniep5
local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ
variable {l d w : Spec} {μ g t q : ℝ} {Y : Mat}
set_option maxHeartbeats 2000000
theorem relations (b : Boundary l) (s : Pentagon l d w)
    (h0 : 0 < d 0) (h1 : 0 < d 1) (h2 : 0 < d 2)
    (hn : Y ≠ 0) (hy : IsSymmNonneg5 Y) (hc : stdCycle5 d w * Y=Y * stdCycle5 d w)
    (hp : ∀ i j, stdCycle5 d w i j * Y i j=0) :
    Relations (d 0-d 3) (d 1-d 3) (w 0) (w 1) (w 2) (w 3) (w 4)
      (Y 0 2) (Y 3 0) (Y 1 3) (Y 4 1) := by
  have pos := chord_pos b s hn hy hc hp
  have y0 : Y 0 0=0 := (mul_eq_zero.mp (hp 0 0)).resolve_left h0.ne'
  have y1 : Y 1 1=0 := (mul_eq_zero.mp (hp 1 1)).resolve_left h1.ne'
  have y2 : Y 2 2=0 := (mul_eq_zero.mp (hp 2 2)).resolve_left h2.ne'
  rw [cycle5_certificate_chords s.hw hy.1 hp] at hc
  have e (i j : Fin 5) := congrArg (fun U : Mat => U i j) hc
  have e1 := e 1 2
  have e2 := e 0 1
  have e3 := e 0 3
  have e4 := e 1 3
  simp [stdCycle5,cycle5,chordCycle5,Matrix.mul_apply,Fin.sum_univ_succ,
    y0,y1,y2,show -(1 : Fin 5) = 4 from rfl] at e1 e2 e3 e4
  exact ⟨pos 0,pos 3,pos 1,pos 4,by linarith only [e1],by linarith only [e2],
    by linarith only [e3],by linarith only [e4]⟩

theorem jet_zero (s : Pentagon l d w)
    (h0 : 0 < d 0) (h1 : 0 < d 1) (h2 : 0 < d 2)
    (j : Jet (d 0-d 3) (d 1-d 3) (w 0) (w 1) (w 2) (w 3) (w 4) g t q) :
    zeroProj (stdCycle5 d w) (stdCycle5 d w*skew t g q-skew t g q*stdCycle5 d w)=0 := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [stdCycle5,cycle5,skew,
    (s.hw _).ne',h0.ne',h1.ne',h2.ne'] <;>
    linarith only [j.eg,j.et,j.eq,j.ez]

theorem jet_trace (b : Boundary l) (s : Pentagon l d w)
    (ha : d 3 < d 0) (hb : d 3 ≤ d 1) (hc : d 3 ≤ d 2)
    (h1 : 0 < d 1) (h2 : 0 < d 2) (hcy : d 2-d 3 < w 1)
    (j : Jet (d 0-d 3) (d 1-d 3) (w 0) (w 1) (w 2) (w 3) (w 4) g t q)
    (hn : Y ≠ 0) (hy : IsSymmNonneg5 Y) (co : stdCycle5 d w * Y=Y * stdCycle5 d w)
    (hp : ∀ i k, stdCycle5 d w i k * Y i k=0) :
    ((stdCycle5 d w*skew t g q-skew t g q*stdCycle5 d w)*(Y*skew t g q-skew t g q*Y)).trace < 0 := by
  have h0 := (s.hd 3).trans_lt ha
  have r := relations b s h0 h1 h2 hn hy co hp
  have hs := jet_sign (sub_pos.mpr ha) (sub_nonneg.mpr hb) (sub_nonneg.mpr hc) hcy
    (s.hw 0) (s.hw 2) (s.hw 3) (s.hw 4) r j
  have y0 : Y 0 0=0 := (mul_eq_zero.mp (hp 0 0)).resolve_left h0.ne'
  have y1 : Y 1 1=0 := (mul_eq_zero.mp (hp 1 1)).resolve_left h1.ne'
  have y2 : Y 2 2=0 := (mul_eq_zero.mp (hp 2 2)).resolve_left h2.ne'
  rw [cycle5_certificate_chords s.hw hy.1 hp]
  simp [trace,diag,stdCycle5,cycle5,skew,chordCycle5,Matrix.mul_apply,Fin.sum_univ_succ,
    y0,y1,y2,show -(1 : Fin 5) = 4 from rfl]
  linarith only [hs,congrArg (fun k => (Y 3 0*t-Y 3 3*g)*k) j.eq,
    congrArg (fun k => (Y 3 3-4*Y 1 3*t)*k) j.eg,congrArg (fun k => Y 2 4*q*k) j.et,
    congrArg (fun k => g*t*k) r.e3,congrArg (fun k => t*k) r.e4,congrArg (fun k => g*k) r.e2]

theorem forbid_three (b : Boundary l) (s : Pentagon l d w)
    (ha : d 3 < d 0) (hb : d 3 ≤ d 1) (hc : d 3 ≤ d 2)
    (h1 : 0 < d 1) (h2 : 0 < d 2) (h : d 2 ≤ max (d 0) (d 4)) : False := by
  have block := b.blocked _ s.nn s.hs
  obtain ⟨X,hn,hy,co,hp⟩ := complementary_certificate s.nn block
  have h0 := (s.hd 3).trans_lt ha
  obtain ⟨g,t,q,j⟩ := choose_jet (sub_pos.mpr ha) (s.hw 0) (s.hw 2) (s.hw 3) (s.hw 4)
    (adjacent_bound b s (s.hd 3) ha.le hb) (relations b s h0 h1 h2 hn hy co hp)
  exact block (simultaneous_second s.nn (skew_ok t g q) (jet_zero s h0 h1 h2 j)
    (fun _ => jet_trace b s ha hb hc h1 h2 (other_bound b s (s.hd 3) hc h) j))
end Persistent
