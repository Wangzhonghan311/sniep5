module
public import Sniep5.LoewyMcDonaldMatching
public import Sniep5.LoewyMcDonaldPath
public import Persistent.Exclude

@[expose] public section
namespace Sniep5.LoewyMcDonald
open Matrix Persistent
local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ
set_option maxHeartbeats 2500000

theorem Frame.full {lam : Spec5} (F : Frame lam) (ho : IsOrdered5 lam)
    (ht : F.A.trace < lam 2) (h0 : 0 < F.Y 0 1) (h1 : 0 < F.Y 1 2)
    (h2 : 0 < F.Y 2 3) (h3 : 0 < F.Y 3 4) : 0 < F.Y 4 0 := by
  by_contra! hn
  have y4 := le_antisymm hn (F.cert.2 4 0)
  have s0 := F.vanishes h0
  have s1 := F.vanishes h1
  have s2 := F.vanishes h2
  have s3 := F.vanishes h3
  have sy := F.nonneg.1.apply
  have e0 := F.entry 0 1
  have e4 := F.entry 4 3
  have e02 := F.entry 0 2
  have e42 := F.entry 4 2
  norm_num [sy 0 1,sy 1 2,sy 2 3,sy 3 4,sy 0 2,sy 2 4,sy 1 4,
    s0,s1,s2,s3,y4] at e0 e4 e02 e42
  simp only [show (-1 : Fin 5) = 4 from rfl,y4,mul_zero,zero_add,add_zero] at e0 e02
  have a : 0 < F.A 0 2 := F.cycle 0
  have b : 0 < F.A 0 3 := by rw [sy 3 0]; exact F.cycle 3
  have c : 0 < F.A 1 4 := by rw [sy 4 1]; exact F.cycle 4
  have d : 0 < F.A 2 4 := F.cycle 2
  have p : 0 < F.A 1 1 := pos_of_mul_pos_left (by
    linarith only [e0,mul_nonneg (F.nonneg.2 0 0) h0.le,mul_pos a h1] :
    0 < F.A 1 1 * F.Y 0 1) h0.le
  have r : 0 < F.A 3 3 := pos_of_mul_pos_left (by
    linarith only [e4,mul_nonneg (F.nonneg.2 4 4) h3.le,mul_pos d h2] :
    0 < F.A 3 3 * F.Y 3 4) h3.le
  have z0 := F.vanishes (pos_of_mul_pos_right (by
    linarith only [e02,mul_nonneg a.le (F.cert.2 2 2),mul_pos b h2] :
    0 < F.A 0 2 * F.Y 0 0) a.le)
  have z4 := F.vanishes (pos_of_mul_pos_right (by
    linarith only [e42,mul_nonneg d.le (F.cert.2 2 2),mul_pos c h1] :
    0 < F.A 2 4 * F.Y 4 4) d.le)

  have g : 0 < F.A 1 3 := F.cycle 1
  have ya := (mul_eq_zero.mp (F.disjoint 1 1)).resolve_left p.ne'
  have yb := (mul_eq_zero.mp (F.disjoint 3 3)).resolve_left r.ne'
  have ee : F.A = stdH (F.A 0 2) (F.A 0 3) (F.A 0 4) (F.A 1 3) (F.A 1 4)
      (F.A 2 4) (F.A 1 1) (F.A 3 3) (F.A 2 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [stdH,z0,z4,s0,s1,s2,s3,sy 0 1,sy 0 2,sy 0 3,
      sy 0 4,sy 1 2,sy 1 3,sy 1 4,sy 2 3,sy 2 4,sy 3 4]
  have yy : F.Y = hCertificate (F.Y 0 0) (F.Y 0 1) (F.Y 1 2) (F.Y 2 2) (F.Y 2 3)
      (F.Y 3 4) (F.Y 4 4) := by
    have y := F.cert.1.apply
    have Y02 := (mul_eq_zero.mp (F.disjoint 0 2)).resolve_left a.ne'
    have Y03 := (mul_eq_zero.mp (F.disjoint 0 3)).resolve_left b.ne'
    have Y13 := (mul_eq_zero.mp (F.disjoint 1 3)).resolve_left g.ne'
    have Y14 := (mul_eq_zero.mp (F.disjoint 1 4)).resolve_left c.ne'
    have Y24 := (mul_eq_zero.mp (F.disjoint 2 4)).resolve_left d.ne'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hCertificate,ya,yb,y4,Y02,Y03,Y13,Y14,Y24,y 0 1,
      y 0 2,y 0 3,y 4 0,y 1 2,y 1 3,y 1 4,y 2 3,y 2 4,y 3 4]
  have ht' : F.A 1 1+F.A 3 3+F.A 2 2 < lam 2 := by
    simp [Matrix.trace,Fin.sum_univ_five,z0,z4] at ht
    linarith
  have hc := F.commute
  have hs := F.spec
  rw [ee,yy] at hc
  rw [ee] at hs
  rcases le_total (F.A 1 1) (F.A 3 3) with pq|qp
  · exact ht'.not_ge (exclude_path a b g c d (F.nonneg.2 2 2) (F.nonneg.2 0 4)
      p pq h0 h1 h2 (F.cert.2 2 2) hc hs ho)
  have rev : F.A.submatrix Fin.revPerm Fin.revPerm =
      stdH (F.A 2 4) (F.A 1 4) (F.A 0 4) (F.A 1 3) (F.A 0 3) (F.A 0 2)
        (F.A 3 3) (F.A 1 1) (F.A 2 2) := by
    conv => lhs; rw [ee]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have ry : F.Y.submatrix Fin.revPerm Fin.revPerm =
      hCertificate (F.Y 4 4) (F.Y 3 4) (F.Y 2 3) (F.Y 2 2) (F.Y 1 2) (F.Y 0 1) (F.Y 0 0) := by
    conv => lhs; rw [yy]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have co : F.A.submatrix Fin.revPerm Fin.revPerm * F.Y.submatrix Fin.revPerm Fin.revPerm =
      F.Y.submatrix Fin.revPerm Fin.revPerm * F.A.submatrix Fin.revPerm Fin.revPerm := by
    rw [submatrix_mul_equiv,submatrix_mul_equiv,F.commute]
  rw [rev,ry] at co
  have spec : HasSpectrum5 (F.A.submatrix Fin.revPerm Fin.revPerm) lam :=
    (charpoly_submatrix_equiv _ _).trans F.spec
  rw [rev] at spec
  rw [add_comm (F.A 1 1)] at ht'
  exact ht'.not_ge (exclude_path d c g b a (F.nonneg.2 2 2) (F.nonneg.2 0 4)
    r qp h3 h2 h1 (F.cert.2 2 2) co spec ho)

private def edge (u : Fin 5 → Bool) (i j : Fin 5) : Bool :=
  (j == i+1 && u i) || (i == j+1 && u j)
private def order (k : Fin 5) (rev : Bool) : Equiv.Perm (Fin 5) :=
  if rev then (Equiv.neg _).trans (Equiv.addRight k) else Equiv.addRight k
private theorem cover : ∀ (u : Fin 5 → Bool) (v : Fin 5), (∃ j, edge u v j = true) →
    ∃ (k : Fin 5) (rev : Bool),
      let e := order k rev
      let b (i : Fin 5) := edge u (e i) (e (i+1)) = true
      (b 0 ∧ b 1 ∧ b 2 ∧ b 3) ∨
      (b 0 ∧ b 1 ∧ b 2 ∧ ¬b 3 ∧ ¬b 4) ∨
      (b 0 ∧ b 1 ∧ ¬b 2 ∧ ¬b 4) ∨
      (¬b 1 ∧ ¬b 3 ∧ ¬b 4 ∧ (e 0 = v ∨ e 1 = v)) := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 5000000 in
    decide +kernel


theorem Frame.cycle_certificate {lam : Spec5} (F : Frame lam) (ho : IsOrdered5 lam)
    (hl : StrictLowTrace lam) :
    ∃ e : Equiv.Perm (Fin 5), ∀ i, 0 < F.Y (e i) (e (i+1)) := by
  classical
  let u (i : Fin 5) := decide (0 < F.Y i (i+1))
  have edge_iff (i j : Fin 5) (hne : i ≠ j) : edge u i j = true ↔ 0 < F.Y i j := by
    simp only [edge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,u,decide_eq_true_eq]
    constructor
    · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩)
      · exact h
      · rwa [F.cert.1.apply]
    intro h
    have cases5 : ∀ i j : Fin 5, i ≠ j → j = i+1 ∨ i = j+1 ∨ j = i+2 ∨ i = j+2 := by decide
    rcases cases5 i j hne with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl,h⟩
    · exact Or.inr ⟨rfl,by rwa [F.cert.1.apply] at h⟩
    · exact (h.ne' (F.chord_zero _)).elim
    · exact (h.ne' ((F.cert.1.apply _ _).trans (F.chord_zero _))).elim
  obtain ⟨v,hv⟩ : ∃ i, 0 < F.A i i := by
    by_contra! hn
    exact hl.1.not_ge (F.spec.trace_eq ▸ Finset.sum_nonpos (fun i _ => hn i))
  have q := (mul_eq_zero.mp (F.disjoint v v)).resolve_left hv.ne'
  obtain ⟨j,hj⟩ := F.row_pos v
  have hjne : v ≠ j := fun h => hj.ne' (h ▸ q)
  obtain ⟨k,rev,hcase⟩ := cover u v ⟨j,(edge_iff v j hjne).2 hj⟩
  let e := order k rev
  have preserves : ∀ (k : Fin 5) (rev : Bool) (i : Fin 5),
      order k rev (i+2) = order k rev i + 2 ∨ order k rev i = order k rev (i+2) + 2 := by decide
  let G := F.reindex e (fun i => by
    rcases preserves k rev i with hh | hh
    · exact hh.symm ▸ F.cycle (e i)
    · rw [F.nonneg.1.apply]
      exact hh.symm ▸ F.cycle (e (i+2)))
  let b (i : Fin 5) := edge u (e i) (e (i+1)) = true
  have ne5 : ∀ i : Fin 5, i ≠ i+1 := by decide
  have adj (i : Fin 5) : b i ↔ 0 < G.Y i (i+1) :=
    edge_iff (e i) (e (i+1)) (fun h => ne5 i (e.injective h))
  have zero (i : Fin 5) (h : ¬ b i) : G.Y i (i+1) = 0 :=
    le_antisymm (le_of_not_gt (h ∘ (adj i).2)) (G.cert.2 _ _)
  have ht : G.A.trace < lam 2 := G.spec.trace_eq ▸ hl.2
  change (b 0 ∧ b 1 ∧ b 2 ∧ b 3) ∨
      (b 0 ∧ b 1 ∧ b 2 ∧ ¬b 3 ∧ ¬b 4) ∨
      (b 0 ∧ b 1 ∧ ¬b 2 ∧ ¬b 4) ∨
      (¬b 1 ∧ ¬b 3 ∧ ¬b 4 ∧ (e 0 = v ∨ e 1 = v)) at hcase
  rcases hcase with ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3,h4⟩ | ⟨h0,h1,h2,h4⟩ | ⟨h1,h3,h4,hv'⟩

  · have p0 := (adj 0).1 h0
    have p1 := (adj 1).1 h1
    have p2 := (adj 2).1 h2
    have p3 := (adj 3).1 h3
    have p4 := G.full ho ht p0 p1 p2 p3
    refine ⟨e,fun i => ?_⟩
    change 0 < G.Y i (i+1)
    fin_cases i <;> assumption
  · exact (G.no_four ho ht ((adj 0).1 h0) ((adj 1).1 h1) ((adj 2).1 h2)
      (zero 3 h3) (zero 4 h4)).elim
  · exact (G.no_three ho ht ((adj 0).1 h0) ((adj 1).1 h1) (zero 2 h2) (zero 4 h4)).elim
  · exact (G.no_matching_at ho ht (zero 1 h1) (zero 3 h3) (zero 4 h4)
      (by
        change 0 < F.A (e 0) (e 0) ∨ 0 < F.A (e 1) (e 1)
        rcases hv' with h | h
        · exact Or.inl (h.symm ▸ hv)
        · exact Or.inr (h.symm ▸ hv))).elim


theorem certificate_cycle {M Y : Mat} {lam : Spec5} (hm : IsSymmNonneg5 M)
    (sp : HasSpectrum5 M lam) (ho : IsOrdered5 lam) (hl : StrictLowTrace lam)
    (hne : Y ≠ 0) (hy : IsSymmNonneg5 Y) (co : M*Y=Y*M) (hd : ∀ i j, M i j*Y i j=0) :
    ∃ e : Equiv.Perm (Fin 5), ∀ i, 0 < Y (e i) (e (i+1)) := by
  obtain ⟨σ,cy⟩ := positive_five_cycle hm sp ho (sp.trace_eq ▸ hl.2)
  let F : Frame lam := ⟨M.submatrix σ σ,Y.submatrix σ σ,⟨hm.1.submatrix _,fun _ _ => hm.2 _ _⟩,
    ⟨hy.1.submatrix _,fun _ _ => hy.2 _ _⟩,by
      intro eq
      apply hne
      ext i j
      simpa using congrArg (fun A : Mat => A (σ.symm i) (σ.symm j)) eq,
    by rw [submatrix_mul_equiv,submatrix_mul_equiv,co],fun _ _ => hd _ _,cy,
    (charpoly_submatrix_equiv M σ).trans sp⟩
  obtain ⟨e,h⟩ := F.cycle_certificate ho hl
  exact ⟨e.trans σ,h⟩
end Sniep5.LoewyMcDonald
