module

public import Sniep5.LoewyMcDonaldGraphs

@[expose] public section

namespace Sniep5.LoewyMcDonald

open Matrix
local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ

/-- The hollow realization with two interchangeable pairs splits into its
even and odd parts. Its determinant is nonpositive even when the odd part is singular. -/
private theorem pair_det (a b g h : ℝ) :
    (!![0,0,a,b,g; 0,0,b,a,g; a,b,0,0,h; b,a,0,0,h; g,g,h,h,0] : Mat).det =
    -4 * (a-b)^2 * (a+b) * g * h := by
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

/-- Two rows exchanged by a positive off-diagonal certificate block.  The
intertwining two-by-two block either has identical rows, or intertwines two
copies of the same weighted transposition. -/
private theorem intertwiner {x z w y a b c d : ℝ} (hx : 0 < x) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (hy : 0 ≤ y) (ha : 0 < a) (hc : 0 ≤ c)
    (h1 : a*z + b*y = x*c) (h2 : a*y + b*w = x*d)
    (h3 : c*z + d*y = x*a) (h4 : c*y + d*w = x*b) :
    (a = c ∧ b = d) ∨ (z = 0 ∧ w = 0 ∧ y = x ∧ c = b ∧ d = a) := by
  by_cases ht : a = c ∧ b = d
  · exact Or.inl ht
  right
  have plus : ((z-x)*(w-x)-y^2)*(a+c) = 0 := by
    linear_combination (w-x)*(h1+h3) - y*(h2+h4)
  have hp := (mul_eq_zero.mp plus).resolve_right (by linarith : a+c ≠ 0)
  have minus : (z+x)*(w+x)-y^2 = 0 := by
    by_contra hn
    apply ht
    constructor
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp _).resolve_left hn
      linear_combination (w+x)*(h1-h3) - y*(h2-h4)
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp _).resolve_left hn
      linear_combination (z+x)*(h2-h4) - y*(h1-h3)
  have he : x*(z+w) = 0 := by linear_combination (minus-hp)/2
  have := (mul_eq_zero.mp he).resolve_left hx.ne'
  have ez : z = 0 := by linarith
  have ew : w = 0 := by linarith
  subst z; subst w
  have ey : y = x := (mul_self_inj_of_nonneg hy hx.le).mp (by linarith only [hp])
  subst y
  exact ⟨rfl,rfl,rfl,by apply (mul_left_cancel₀ hx.ne'); linarith only [h1],
    by apply (mul_left_cancel₀ hx.ne'); linarith only [h2]⟩

theorem Frame.no_matching_at {lam : Spec5} (F : Frame lam) (ho : IsOrdered5 lam)
    (ht : F.A.trace < lam 2) (h12 : F.Y 1 2 = 0) (h34 : F.Y 3 4 = 0)
    (h40 : F.Y 4 0 = 0) (hpos : 0 < F.A 0 0 ∨ 0 < F.A 1 1) : False := by
  have sy := F.nonneg.1.apply
  have sY := F.cert.1.apply
  have z02 := F.chord_zero 0
  have z13 := F.chord_zero 1
  have z24 := F.chord_zero 2
  have z30 := F.chord_zero 3
  have z41 := F.chord_zero 4
  norm_num at z02 z13 z24 z30 z41
  have hx : 0 < F.Y 0 1 := by
    rcases hpos with h | h
    · have h0 := (mul_eq_zero.mp (F.disjoint 0 0)).resolve_left h.ne'
      obtain ⟨j,hj⟩ := F.row_pos 0
      fin_cases j <;> simp [sY 4 0,sY 3 0,h40,z30,z02,h0] at hj; exact hj
    · have h1 := (mul_eq_zero.mp (F.disjoint 1 1)).resolve_left h.ne'
      obtain ⟨j,hj⟩ := F.row_pos 1
      fin_cases j <;> simp [sY 0 1,sY 4 1,h1,h12,z13,z41] at hj; exact hj
  have a01 := F.vanishes hx
  have eq01 := F.entry 0 1
  norm_num [sy 0 1,a01,h12] at eq01
  simp only [show (-1 : Fin 5) = 4 from rfl,h40,mul_zero,zero_add] at eq01
  have diag := mul_right_cancel₀ hx.ne' eq01
  have d0 : 0 < F.A 0 0 := hpos.elim id (diag ▸ id)
  have q0 := (mul_eq_zero.mp (F.disjoint 0 0)).resolve_left d0.ne'
  have q1 := (mul_eq_zero.mp (F.disjoint 1 1)).resolve_left (diag ▸ d0).ne'
  have entry (i j : Fin 5) := F.entry i j
  have e02 := entry 0 2
  have e03 := entry 0 3
  have e12 := entry 1 2
  have e13 := entry 1 3
  have e04 := entry 0 4
  have e14 := entry 1 4
  have e24 := entry 2 4
  have e34 := entry 3 4
  norm_num [h12,h34,h40,q0,q1,sy 0 2,sy 0 3,sy 0 4,sy 1 2,sy 1 3,sy 1 4,
    sy 2 4,sy 3 4] at e02 e03 e12 e13 e04 e14 e24 e34
  simp only [show (-1 : Fin 5) = 4 from rfl,h40,mul_zero,zero_add]
    at e02 e03 e04
  have g : F.A 0 4 = F.A 1 4 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left (by linarith [F.cert.2 4 4] : F.Y 4 4 + F.Y 0 1 ≠ 0)
    linear_combination e04 - e14
  let B := F.A - diagonal F.A.diag
  have hdet : 0 < B.det := hollow_det_pos F.nonneg F.spec ho ht
  obtain twins | ⟨q2,q3,y,c,d⟩ := intertwiner (a := F.A 0 2) (b := F.A 0 3) (c := F.A 1 2) (d := F.A 1 3) hx (F.cert.2 2 2) (F.cert.2 3 3)
    (F.cert.2 2 3) (F.cycle 0) (F.nonneg.2 1 2)
    (by linarith only [e02]) (by linarith only [e03])
    (by linarith only [e12]) (by linarith only [e13])
  · have same : B 0 = B 1 := by
      funext j
      fin_cases j <;> simp [B,diag,sy 0 1,a01,twins.1,twins.2,g]
    exact hdet.ne' (Matrix.det_zero_of_row_eq (by decide : (0 : Fin 5) ≠ 1) same)
  · have a23 := F.vanishes (y ▸ hx : 0 < F.Y 2 3)
    have h : F.A 2 4 = F.A 3 4 := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp _).resolve_left (by linarith [F.cert.2 4 4] : F.Y 4 4 + F.Y 0 1 ≠ 0)
      simp only [q2,q3,y,mul_zero,zero_add] at e24 e34
      linear_combination e24 - e34
    let a := F.A 0 2
    let b := F.A 0 3
    have form : B = !![0,0,a,b,F.A 0 4; 0,0,b,a,F.A 0 4; a,b,0,0,F.A 2 4;
                       b,a,0,0,F.A 2 4; F.A 0 4,F.A 0 4,F.A 2 4,F.A 2 4,0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B,a,b,diag,sy 0 1,sy 0 2,
        sy 0 3,sy 0 4,sy 1 2,sy 1 3,sy 1 4,sy 2 3,sy 2 4,sy 3 4,a01,a23,c,d,g,h]
    rw [form,pair_det] at hdet
    have ha : 0 ≤ a := F.nonneg.2 _ _
    have hb : 0 ≤ b := F.nonneg.2 _ _
    exact hdet.not_ge (by have := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (a-b))
      (add_nonneg ha hb)) (F.nonneg.2 0 4)) (F.nonneg.2 2 4); linarith only [this])

end Sniep5.LoewyMcDonald
