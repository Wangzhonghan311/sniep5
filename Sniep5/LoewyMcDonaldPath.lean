module

public import Sniep5.LoewyMcDonaldGraphs
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

namespace Sniep5.LoewyMcDonald

open Matrix
local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ
local notation "Four" => Matrix (Fin 4) (Fin 4) ℝ

/-- A three-vertex component of the certificate has an isolated middle
coordinate in the realization. The two endpoints have a positive eigenvector
with eigenvalue equal to this middle diagonal. -/
theorem Frame.no_three {lam : Spec5} (F : Frame lam) (ho : IsOrdered5 lam)
    (ht : F.A.trace < lam 2) (hx : 0 < F.Y 0 1) (hy : 0 < F.Y 1 2)
    (hz : F.Y 2 3 = 0) (hw : F.Y 4 0 = 0) : False := by
  have h01 := F.vanishes hx
  have h12 := F.vanishes hy
  have e1 := F.entry 0 1
  have e2 := F.entry 2 1
  have sy := F.nonneg.1.apply
  norm_num [show (-1 : Fin 5) = 4 from rfl,sy 0 1,sy 1 2,sy 0 2,h01,h12,hz,hw] at e1 e2
  simp only [show (-1 : Fin 5) = 4 from rfl, hw, mul_zero, zero_add] at e1
  have h0 : (F.A 1 1 - F.A 0 0) * F.Y 0 1 = F.A 0 2 * F.Y 1 2 := by linarith only [e1]
  have h2 : (F.A 1 1 - F.A 2 2) * F.Y 1 2 = F.A 0 2 * F.Y 0 1 := by linarith only [e2]
  let B : Matrix (Fin 5) (Fin 3) ℝ := !![1,0,0;0,1,0;0,0,1;0,0,0;0,0,0]
  have hbound : lam 2 ≤ F.A 1 1 := by
    apply F.spec.third_le_of_compression F.nonneg.1 ho B
    · ext i j; fin_cases i <;> fin_cases j <;> simp [B,Matrix.mul_apply,Fin.sum_univ_succ]
    intro x
    have henergy : (F.A 1 1 - F.A 0 0) * x 0 ^ 2 - 2 * F.A 0 2 * x 0 * x 2 +
        (F.A 1 1 - F.A 2 2) * x 2 ^ 2 ≥ 0 := by
      apply nonneg_of_mul_nonneg_right _ (mul_pos hx hy)
      have id : F.Y 0 1 * F.Y 1 2 * ((F.A 1 1 - F.A 0 0) * x 0 ^ 2 -
          2 * F.A 0 2 * x 0 * x 2 + (F.A 1 1 - F.A 2 2) * x 2 ^ 2) =
            F.A 0 2 * (F.Y 1 2 * x 0 - F.Y 0 1 * x 2)^2 := by
        linear_combination F.Y 1 2 * x 0^2 * h0 + F.Y 0 1 * x 2^2 * h2
      rw [id]
      exact mul_nonneg (F.nonneg.2 _ _) (sq_nonneg _)
    simp [B,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
      sy 0 1,sy 1 2,sy 0 2,h01,h12]
    linarith only [henergy]
  exact ht.not_ge (hbound.trans (diag_le_trace F.nonneg.2 1))

/-- A nonnegative bordering column which is a positive eigenvector of the
four-by-four principal block cannot give three eigenvalues above the trace
when the block has a missing edge. Project the two endpoint coordinates
perpendicularly to the bordering column and adjoin the fifth coordinate. -/
private theorem border_bound {A : Mat} {lam : Spec5} (hm : IsSymmNonneg5 A)
    (hs : HasSpectrum5 A lam) (ho : IsOrdered5 lam)
    (C : Four) (p : Fin 4 → ℝ) (r : ℝ)
    (hC : ∀ i j : Fin 4, A i.castSucc j.castSucc = C i j)
    (hp : ∀ i : Fin 4, A i.castSucc 4 = p i)
    (he : C *ᵥ p = r • p) (hpos : ∀ i, 0 < p i) (h01 : C 0 1 = 0) :
    lam 2 ≤ A.trace := by
  have sc : C.IsSymm := by ext i j; exact (hC j i).symm.trans ((hm.1.apply _ _).trans (hC i j))
  have nonneg (i j) : 0 ≤ C i j := hC i j ▸ hm.2 _ _
  have d (i : Fin 4) : C i i ≤ r := by
    have entry := congrFun he i
    change (∑ j, C i j * p j) = r * p i at entry
    have bound := Finset.single_le_sum (f := fun j => C i j * p j)
      (fun j _ => mul_nonneg (nonneg _ _) (hpos j).le) (Finset.mem_univ i)
    exact le_of_not_gt fun h => (mul_lt_mul_of_pos_right h (hpos i)).not_ge (entry ▸ bound)
  let m := max (C 0 0) (C 1 1)
  have hmr : m ≤ r := max_le (d 0) (d 1)
  have hmt : m ≤ A.trace := max_le ((hC 0 0) ▸ diag_le_trace hm.2 _)
    ((hC 1 1) ▸ diag_le_trace hm.2 _)
  let N := p ⬝ᵥ p
  have hpne : p ≠ 0 := fun h => (hpos 2).ne' (congrFun h 2)
  have hN : 0 < N := by simpa [N] using dotProduct_self_star_pos_iff.mpr hpne
  let B : Matrix (Fin 5) (Fin 3) ℝ := of fun i j =>
    if i = 4 then (if j = 2 then 1 else 0) else
    (if i.val = j.val ∧ j ≠ 2 then 1 else 0) -
      p (Fin.ofNat 4 i.val) * (![p 0,p 1,0] j) / N
  by_contra! ht
  apply lt_irrefl (lam 2)
  apply hs.third_lt_of_rayleigh_lt hm.1 ho B
  intro x hx
  let v : Fin 4 → ℝ := ![x 0,x 1,0,0]
  let k := (p ⬝ᵥ v) / N
  let w := v - k • p
  let z := B *ᵥ x
  have hk : k * (p ⬝ᵥ p) = p ⬝ᵥ v := div_mul_cancel₀ _ hN.ne'
  have hw : p ⬝ᵥ w = 0 := by simp [w,dotProduct_sub,dotProduct_smul,smul_eq_mul,hk]
  have hz (i : Fin 4) : z i.castSucc = w i := by
    change z i.castSucc = v i - k * p i
    fin_cases i <;> simp [z,B,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,v,k,Fin.ofNat] <;> ring
  have hz4 : z 4 = x 2 := by simp [z,B,Matrix.mulVec,dotProduct]
  have hnz : z ≠ 0 := by
    intro h
    have hwi (i : Fin 4) : w i = 0 := (hz i).symm.trans (congrFun h i.castSucc)
    have h2 := hwi 2
    change 0 - k * p 2 = 0 at h2
    have hzero : k = 0 := (mul_eq_zero.mp (by linarith : k * p 2 = 0)).resolve_right (hpos 2).ne'
    apply hx
    ext i
    fin_cases i
    · simpa [w,v,hzero] using hwi 0
    · simpa [w,v,hzero] using hwi 1
    · exact hz4.symm.trans (congrFun h 4)
  have bound : v ⬝ᵥ (C *ᵥ v) ≤ m * (v ⬝ᵥ v) := by
    simp [v,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,sc.apply 0 1,h01]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (le_max_left (C 0 0) (C 1 1))) (sq_nonneg (x 0)),
      mul_nonneg (sub_nonneg.mpr (le_max_right (C 0 0) (C 1 1))) (sq_nonneg (x 1)),
      show m = max (C 0 0) (C 1 1) from rfl]
  have hcomm : p ⬝ᵥ (C *ᵥ v) = r * (p ⬝ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, sc.eq, he, smul_dotProduct,smul_eq_mul]
  have hvp := dotProduct_comm v p
  have wbound : w ⬝ᵥ (C *ᵥ w) ≤ m * (w ⬝ᵥ w) := by
    simp only [w,mulVec_sub,mulVec_smul,he,sub_dotProduct,dotProduct_sub,
      dotProduct_smul,smul_dotProduct,smul_eq_mul,hcomm,hvp]
    nlinarith only [bound, mul_nonneg (sub_nonneg.mpr hmr) (mul_nonneg (sq_nonneg k) hN.le),
      hk, show N = p ⬝ᵥ p from rfl, show k^2 * N = k * (p ⬝ᵥ v) by dsimp [N]; linear_combination k * hk,
      show r * k^2 * N = r*k*(p ⬝ᵥ v) by dsimp [N]; linear_combination r*k*hk,
      show m * k^2 * N = m*k*(p ⬝ᵥ v) by dsimp [N]; linear_combination m*k*hk]
  have znorm : z ⬝ᵥ z = w ⬝ᵥ w + (x 2)^2 := by
    simp only [dotProduct,Fin.sum_univ_castSucc (fun j => z j * z j),show Fin.last 4 = 4 from rfl,hz,hz4,pow_two]
  have lastSum : (∑ j, A 4 j * z j) = p ⬝ᵥ w + A 4 4 * x 2 := by
    rw [Fin.sum_univ_castSucc]
    simp only [show Fin.last 4 = 4 from rfl, hz, hz4, hm.1.apply _ 4, hp, dotProduct]
  have zenergy : z ⬝ᵥ (A *ᵥ z) = w ⬝ᵥ (C *ᵥ w) + A 4 4 * (x 2)^2 := by
    change (∑ i, z i * ∑ j, A i j * z j) = _
    rw [Fin.sum_univ_castSucc]
    simp only [show Fin.last 4 = 4 from rfl, hz4, lastSum]
    simp only [Fin.sum_univ_castSucc (fun j => A (Fin.castSucc _) j * z j),show Fin.last 4 = 4 from rfl,hz,hz4,hC,hp]
    change (∑ i, w i * ((C *ᵥ w) i + p i * x 2)) +
      x 2 * ((p ⬝ᵥ w) + A 4 4 * x 2) = _
    simp only [mul_add, Finset.sum_add_distrib, dotProduct]
    have hzsum : (∑ i, w i * (p i * x 2)) = 0 := by
      simp only [← mul_assoc,← Finset.sum_mul]
      change (w ⬝ᵥ p) * x 2 = 0
      rw [dotProduct_comm,hw,zero_mul]
    rw [hzsum, show (∑ i, p i * w i) = 0 from hw]; ring
  have wnorm : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have zpos : 0 < z ⬝ᵥ z := by simpa using dotProduct_self_star_pos_iff.mpr hnz
  change z ⬝ᵥ (A *ᵥ z) < lam 2 * (z ⬝ᵥ z)
  have lift := mul_lt_mul_of_pos_right ht zpos
  rw [znorm] at lift
  rw [zenergy,znorm]
  nlinarith only [wbound,lift,mul_nonneg (sub_nonneg.mpr hmt) wnorm,
    mul_nonneg (sub_nonneg.mpr (diag_le_trace hm.2 4)) (sq_nonneg (x 2))]

/-- For a four-vertex path the certificate's tridiagonal principal block
has one-dimensional eigenspaces. Its bordering column is positive and the
commuting principal block preserves its span. -/
theorem Frame.no_four {lam : Spec5} (F : Frame lam) (ho : IsOrdered5 lam)
    (ht : F.A.trace < lam 2) (hx : 0 < F.Y 0 1) (hy : 0 < F.Y 1 2)
    (hz : 0 < F.Y 2 3) (hs : F.Y 3 4 = 0) (hw : F.Y 4 0 = 0) : False := by
  let C := F.A.submatrix (Fin.castSucc : Fin 4 → Fin 5) Fin.castSucc
  let T := F.Y.submatrix (Fin.castSucc : Fin 4 → Fin 5) Fin.castSucc
  let p (i : Fin 4) := F.A i.castSucc 4
  let q := F.Y 4 4
  have sY := F.cert.1.apply
  have zeroCol (i : Fin 4) : F.Y i.castSucc 4 = 0 := by
    fin_cases i
    · exact (sY 4 0).trans hw
    · exact (sY 4 1).trans (F.chord_zero 4)
    · exact F.chord_zero 2
    · exact hs
  have zeroRow (i : Fin 4) : F.Y 4 i.castSucc = 0 := (sY _ _).trans (zeroCol i)
  have entry (i j : Fin 5) := congrArg (fun M : Mat => M i j) F.commute
  have tp : T *ᵥ p = q • p := by
    ext i
    have eq := entry i.castSucc 4
    simp only [Matrix.mul_apply,Fin.sum_univ_castSucc (n := 4),show Fin.last 4 = 4 from rfl,
      zeroCol,mul_zero,Finset.sum_const_zero,zero_add,zero_mul,add_zero] at eq
    exact eq.symm.trans (mul_comm _ _)
  have tc : T * C = C * T := by
    ext i j
    have eq := entry i.castSucc j.castSucc
    simp only [Matrix.mul_apply,Fin.sum_univ_castSucc (n := 4),show Fin.last 4 = 4 from rfl,
      zeroCol,zeroRow,mul_zero,zero_mul,add_zero] at eq
    exact eq.symm
  have z02 : T 0 2 = 0 := F.chord_zero 0
  have z03 : T 0 3 = 0 := (sY 3 0).trans (F.chord_zero 3)
  have z13 : T 1 3 = 0 := F.chord_zero 1
  have st : T.IsSymm := F.cert.1.submatrix _
  have t01 : 0 < T 0 1 := hx
  have t12 : 0 < T 1 2 := hy
  have t23 : 0 < T 2 3 := hz
  have h1 : 0 < p 1 := by change 0 < F.A 1 4; rw [F.nonneg.1.apply 4 1]; exact F.cycle 4
  have h2 : 0 < p 2 := F.cycle 2
  have pp (i : Fin 4) : 0 < p i := by
    fin_cases i
    · apply (F.nonneg.2 _ _).lt_of_ne'
      intro h
      change p 0 = 0 at h
      have e := congrFun tp 0
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,z02,z03,h] at e
      exact e.elim t01.ne' h1.ne'
    · exact h1
    · exact h2
    · apply (F.nonneg.2 _ _).lt_of_ne'
      intro h
      change p 3 = 0 at h
      have e := congrFun tp 3
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,st.apply 0 3,st.apply 1 3,
        st.apply 2 3,z03,z13,h] at e
      exact e.elim t23.ne' h2.ne'
  have simple (v : Fin 4 → ℝ) (hv : T *ᵥ v = q • v) (h0 : v 0 = 0) : v = 0 := by
    have e0 := congrFun hv 0
    have e1 := congrFun hv 1
    have e2 := congrFun hv 2
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,z02,z03,h0,t01.ne'] at e0
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,z13,h0,e0,t12.ne'] at e1
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,h0,e0,e1,t23.ne'] at e2
    ext i
    fin_cases i <;> assumption
  let r := (C *ᵥ p) 0 / p 0
  have cp : C *ᵥ p = r • p := by
    apply sub_eq_zero.mp
    apply simple
    · rw [mulVec_sub,mulVec_mulVec,tc,← mulVec_mulVec,tp,mulVec_smul,mulVec_smul,tp,smul_sub]
      rw [smul_comm r q]
    · change (C *ᵥ p) 0 - (C *ᵥ p) 0 / p 0 * p 0 = 0
      rw [div_mul_cancel₀ _ (pp 0).ne',sub_self]
  exact ht.not_ge (border_bound F.nonneg F.spec ho C p r (fun _ _ => rfl)
    (fun _ => rfl) cp pp (F.vanishes hx))

end Sniep5.LoewyMcDonald
