module
public import Persistent.ReadCycle
public import Persistent.Sufficiency
public section
namespace Persistent
open Matrix Sniep5

theorem boundary_test {r a b c d R : ℝ} (hu : r+a=c+d-b+1) (hb : 1 < b)
    (hc : c ≤ d) (hR : R ∈ Set.Icc d r) (h : Boundary (along (r+a) b c d R)) :
    R ∈ candidates (r+a) b c d ∨ ∃ z H, pair r a b c d z H := by
  obtain ⟨p,q,w,hp,hq,po,s⟩ := sparse h
  have pq : p+q=1 := by
    have tr := s.hs.trace_eq
    simp [trace,diag,stdCycle5,cycle5,Fin.sum_univ_succ,trace5_eq,along] at tr
    linarith
  have ed (i j : Fin 5) (eq : w i^2=w j^2) : w i=w j := by nlinarith [s.hw i,s.hw j]
  rcases cycle_data h s hp hq po pq with ⟨q0,eA,eB⟩|⟨e,eA,eC⟩|⟨l,m,η,rem⟩
  · left
    have sp : HasSpectrum5 (cycle5 0 0 p 0 q (w 3) (w 4) (w 0) (w 1) (w 2))
        (along (r+a) b c d R) := (s.rot 3).hs
    rw [ed 4 0 eA,ed 3 1 eB,q0] at sp
    exact reflection_needed (Or.inl (by linarith : p=1)) (by linarith : (0:ℝ)=(1-p)/2)
      (s.hw 1) (s.hw 0) (s.hw 2) sp h.ho h.hl
  · left
    have sp : HasSpectrum5 (cycle5 0 p 0 q 0 (w 4) (w 0) (w 1) (w 2) (w 3))
        (along (r+a) b c d R) := (s.rot 4).hs
    rw [ed 0 1 eA,ed 2 4 eC,e] at sp
    exact reflection_needed (Or.inr (rfl : (0:ℝ)=0)) (by linarith : q=(1-0)/2)
      (s.hw 4) (s.hw 1) (s.hw 3) sp h.ho h.hl
  · right
    obtain ⟨z,u,k,t,seed⟩ := get_seed rem
    let H := R*(r+a-R)
    obtain ⟨ek,ej,el,en⟩ := read_cycle hu (rfl : H=R*(r+a-R)) pq s rfl rfl rfl rfl
    have chart := forward_chart seed ek ej el en
    have hz : 1/2 < z := by linarith only [pq,po,seed.hz]
    obtain ⟨h1,h2⟩ := hR
    have hlo : r*a ≤ H := by unfold H; nlinarith
    have hhi : H ≤ d*(r+a-d) := by unfold H; nlinarith
    exact ⟨z,H,to_pair hz hlo hhi chart⟩

theorem normalized_necessary (r a b c d : ℝ) (hu : r+a=c+d-b+1) (hb : 1 < b)
    (ha : b ≤ a) (hc : c ≤ d) (hd : d ≤ r) (hbc : -c ≤ b)
    (h : Realizable (along (r+a) b c d r)) :
    (∃ R ∈ candidates (r+a) b c d, d ≤ R ∧ R ≤ r) ∨ ∃ z H, pair r a b c d z H := by
  obtain ⟨R,hR,hr,_,cert⟩ := minimum_certificate (r+a) b c d r hd (by linarith)
    (by linarith) hbc hc h
  have ho : IsOrdered5 (along (r+a) b c d R) := by
    obtain ⟨h1,h2⟩ := hR
    simp [IsOrdered5,along]
    repeat' first | constructor | linarith
  have hl : StrictLowTrace (along (r+a) b c d R) := by
    simp [StrictLowTrace,trace5_eq,along]
    constructor <;> linarith
  have bd : Boundary (along (r+a) b c d R) := ⟨ho,hl,hr,fun _ hm sp => (cert _ hm sp).1⟩
  exact (boundary_test hu hb hc hR bd).imp_left (fun h => ⟨R,h,hR⟩)

theorem necessary (l : Spec) (ho : Ordered l) (h : Realizable l) : criterion l := by
  by_cases reg : (∑ i, l i) ≤ 0 ∨ l 2 ≤ ∑ i, l i
  · exact (regular_region l ho reg).mp h
  push Not at reg
  obtain ⟨hp,hs,hm⟩ := screen l ho h
  obtain ⟨hu,hb,ha,hc,hd,hbc,he⟩ := normalized_data l ho hp rfl reg.1 reg.2
  exact ⟨hp,hs,hm,Or.inr (Or.inr ⟨reg.1,normalized_necessary _ _ _ _ _ hu hb ha hc hd hbc (he.mpr h)⟩)⟩

theorem criterion_iff (l : Spec) (ho : Ordered l) : Realizable l ↔ criterion l :=
  ⟨necessary l ho,sufficient l ho⟩
end Persistent
