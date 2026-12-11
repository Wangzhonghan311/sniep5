module

public import Sniep5.HPatternExclusion
public import Sniep5.Q1Q2Reductions
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-! Complementary weighted five-cycles, in the two numberings of Section 5. -/

@[expose] public section

namespace Sniep5

open Matrix Polynomial

local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ

/-- Cycle order, with edge `a i` joining `i` to `i+1`. -/
def stdCycle5 (d a : Fin 5 → ℝ) : Mat :=
  cycle5 (d 0) (d 1) (d 2) (d 3) (d 4) (a 0) (a 1) (a 2) (a 3) (a 4)

/-- Certificate-cycle order, with `x i` joining `i-1` to `i+1`. -/
def chordCycle5 (d x : Fin 5 → ℝ) : Mat :=
  !![d 0, 0, x 1, x 4, 0;
     0, d 1, 0, x 2, x 0;
     x 1, 0, d 2, 0, x 3;
     x 4, x 2, 0, d 3, 0;
     0, x 0, x 3, 0, d 4]

def IsReflectCycle5 (M : Mat) : Prop :=
  ∃ (g e h x y z : ℝ) (σ : Equiv.Perm (Fin 5)),
    0 ≤ g ∧ 0 ≤ e ∧ 0 ≤ h ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      M.submatrix σ σ = reflect5 g e h x y z

theorem stdCycle5_isSymm (d a : Spec5) : (stdCycle5 d a).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem stdCycle5_nonneg {d a : Spec5} (hd : ∀ i, 0 ≤ d i) (ha : ∀ i, 0 < a i) :
    IsSymmNonneg5 (stdCycle5 d a) := by
  refine ⟨stdCycle5_isSymm .., ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact hd _ | exact (ha _).le | exact le_rfl

private def patternCycleOrder : Equiv.Perm (Fin 5) where
  toFun := ![0,1,4,3,2]
  invFun := ![0,1,4,3,2]
  left_inv := by decide
  right_inv := by decide

theorem ZeroPatternC.exists_stdCycle5 {M : Mat} (hm : M.IsSymm) (hp : ZeroPatternC M) :
    ∃ (σ : Equiv.Perm (Fin 5)) (d a : Spec5),
      (∀ i, 0 ≤ d i) ∧ (∀ i, 0 < a i) ∧ M.submatrix σ σ = stdCycle5 d a := by
  obtain ⟨σ, hs⟩ := hp
  let π := patternCycleOrder.trans σ
  let B := M.submatrix π π
  refine ⟨π, fun i => B i i, fun i => B i (i+1), ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (show 0 < M (σ 0) (σ 0) from hs 0 0).le
    · exact hs 1 1
    · exact hs 4 4
    · exact hs 3 3
    · exact le_of_eq (hs 2 2).symm
  · intro i
    fin_cases i <;> first | exact hs 0 1 | exact hs 1 4 | exact hs 4 3
                          | exact hs 3 2 | exact hs 2 0
  · ext i j
    fin_cases i <;> fin_cases j <;> first
      | rfl | exact hm.apply _ _
      | exact hs 0 4 | exact hs 4 0 | exact hs 0 3 | exact hs 3 0
      | exact hs 1 3 | exact hs 3 1 | exact hs 1 2 | exact hs 2 1
      | exact hs 4 2 | exact hs 2 4

/-- Switching from the matrix-cycle order to the order of its complementary cycle. -/
def certificateCycleOrder : Equiv.Perm (Fin 5) where
  toFun := ![0,2,4,1,3]
  invFun := ![0,3,1,4,2]
  left_inv := by decide
  right_inv := by decide

theorem stdCycle5_certificate_order (d a : Spec5) :
    (stdCycle5 d a).submatrix certificateCycleOrder certificateCycleOrder =
      chordCycle5 (d ∘ certificateCycleOrder) ![a 2,a 4,a 1,a 3,a 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem cycle5_certificate_shape {d x : Spec5} {Y : Mat} (hx : ∀ i, 0 < x i)
    (hy : Y.IsSymm) (hc : ∀ i j, chordCycle5 d x i j * Y i j = 0) :
    Y = stdCycle5 (fun i => Y i i) (fun i => Y i (i+1)) := by
  have hz (i j : Fin 5) (hn : chordCycle5 d x i j ≠ 0) : Y i j = 0 :=
    (mul_eq_zero.mp (hc i j)).resolve_left hn
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact hy.apply _ _ | exact hz _ _ (hx _).ne'

theorem cycle5_certificate_chords {d a : Spec5} {Y : Mat} (ha : ∀ i, 0 < a i)
    (hy : Y.IsSymm) (hc : ∀ i j, stdCycle5 d a i j * Y i j = 0) :
    Y = chordCycle5 (fun i => Y i i) (fun i => Y (i-1) (i+1)) := by
  have hz (i j : Fin 5) (hn : stdCycle5 d a i j ≠ 0) : Y i j = 0 :=
    (mul_eq_zero.mp (hc i j)).resolve_left hn
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact hy.apply _ _ | exact hz _ _ (ha _).ne'

/-- The ten commutator equations (cy1) and (cy2). -/
theorem cycle5_commutator_equations {d x q w : Spec5}
    (hc : chordCycle5 d x * stdCycle5 q w = stdCycle5 q w * chordCycle5 d x) :
    (∀ i, (d i-d (i+1))*w i + x (i+1)*w (i+1) - x i*w (i-1) = 0) ∧
    (∀ i, x i*(q (i+1)-q (i-1)) + x (i-2)*w (i+1) - x (i+2)*w (i-2) = 0) := by
  constructor <;> intro i
  · have h := congrArg (fun A : Mat => A i (i+1)) hc
    fin_cases i <;> simp [stdCycle5, chordCycle5, cycle5, Matrix.mul_apply,
      Fin.sum_univ_succ, Fin.reduceFinMk, show -(1 : Fin 5) = 4 from rfl] at h ⊢ <;> linear_combination h
  · have h := congrArg (fun A : Mat => A (i-1) (i+1)) hc
    fin_cases i <;> simp [stdCycle5, chordCycle5, cycle5, Matrix.mul_apply,
      Fin.sum_univ_succ, Fin.reduceFinMk, show -(1 : Fin 5) = 4 from rfl, show -(2 : Fin 5) = 3 from rfl] at h ⊢ <;> linear_combination h

def cycleFlux (a : Spec5) (Y : Mat) (i : Fin 5) : ℝ := a i * a (i+1) * Y i (i+2)

theorem cycle5_flux {d a : Spec5} {Y : Mat} (ha : ∀ i, 0 < a i) (hy : Y.IsSymm)
    (hp : ∀ i j, stdCycle5 d a i j * Y i j = 0)
    (hc : stdCycle5 d a * Y = Y * stdCycle5 d a) (i : Fin 5) :
    cycleFlux a Y (i-1) - cycleFlux a Y i = a i ^ 2 * (Y i i - Y (i+1) (i+1)) := by
  have h := congrArg (fun A : Mat => A i (i+1)) hc
  let T := chordCycle5 (fun i => Y i i) (fun i => Y (i-1) (i+1))
  have hY : Y = T := cycle5_certificate_chords ha hy hp
  conv at h => lhs; rw [hY]
  conv at h => rhs; rw [hY]
  have entry (j k : Fin 5) := congrArg (fun A : Mat => A j k) hY
  unfold cycleFlux
  rw [entry (i-1) _, entry i (i+2)]
  fin_cases i <;> simp [T, stdCycle5, chordCycle5, cycle5, Matrix.mul_apply,
    Fin.sum_univ_succ, Fin.reduceFinMk, show -(1 : Fin 5) = 4 from rfl] at h ⊢
  all_goals first | linear_combination a 0 * h | linear_combination a 1 * h | linear_combination a 2 * h | linear_combination a 3 * h | linear_combination a 4 * h

def rotation5 (k : Fin 5) : Equiv.Perm (Fin 5) where
  toFun i := k + i
  invFun i := i - k
  left_inv i := by simp [add_comm k i]
  right_inv i := by simp [add_comm k]

private theorem stdCycle5_apply (d a : Spec5) (i j : Fin 5) :
    stdCycle5 d a i j = if i = j then d i else if i+1 = j then a i
      else if j+1 = i then a j else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem stdCycle5_rotate (d a : Spec5) (k : Fin 5) :
    (stdCycle5 d a).submatrix (rotation5 k) (rotation5 k) =
      stdCycle5 (d ∘ rotation5 k) (a ∘ rotation5 k) := by
  ext i j
  simp [Matrix.submatrix_apply, stdCycle5_apply, rotation5, add_assoc]

theorem reflect_of_parameters (d a : Spec5) (hd : ∀ i, 0 ≤ d i) (ha : ∀ i, 0 < a i)
    (hd1 : d 1 = d 4) (hd2 : d 2 = d 3) (ha0 : a 0 = a 4) (ha1 : a 1 = a 3) :
    IsReflectCycle5 (stdCycle5 d a) := by
  refine ⟨d 2,d 1,d 0,a 1,a 0,a 2,rotation5 3,hd _,hd _,hd _,ha _,ha _,ha _,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> first
    | rfl | exact hd1.symm | exact hd2.symm | exact ha0.symm | exact ha1.symm

theorem IsReflectCycle5.of_submatrix {M : Mat} {σ : Equiv.Perm (Fin 5)}
    (h : IsReflectCycle5 (M.submatrix σ σ)) : IsReflectCycle5 M := by
  obtain ⟨g,e,h,x,y,z,π,hg,he,hh,hx,hy,hz,hm⟩ := h
  exact ⟨g,e,h,x,y,z,π.trans σ,hg,he,hh,hx,hy,hz,hm⟩


/-! ## 5.1. Certificates with zero diagonal -/

/-- The common flux of a nonzero certificate with vanishing diagonal is positive. -/
theorem cycle5_q0_common_flux {d a : Spec5} {Y : Mat} (ha : ∀ i, 0 < a i)
    (hn : Y ≠ 0) (hy : IsSymmNonneg5 Y) (hc : stdCycle5 d a*Y=Y*stdCycle5 d a)
    (hp : ∀ i j, stdCycle5 d a i j*Y i j=0) (hq : ∀ i, Y i i=0) :
    ∃ f : ℝ, 0 < f ∧ ∀ i, cycleFlux a Y i=f := by
  let F := cycleFlux a Y
  have step (i : Fin 5) : F i=F (i+1) := by
    simpa [F,hq,sub_eq_zero] using cycle5_flux ha hy.1 hp hc (i+1)
  have eq (i : Fin 5) : F i=F 0 := by
    fin_cases i <;> first
      | rfl | exact (step 0).symm | exact ((step 0).trans (step 1)).symm
      | exact (step 3).trans (step 4) | exact step 4
  refine ⟨F 0,lt_of_le_of_ne (mul_nonneg (mul_pos (ha _) (ha _)).le (hy.2 _ _)) ?_,eq⟩
  intro h
  apply hn
  have chord (i : Fin 5) : Y i (i+2) = 0 :=
    (mul_eq_zero.mp ((eq i).trans h.symm)).resolve_left (mul_pos (ha _) (ha _)).ne'
  rw [cycle5_certificate_chords ha hy.1 hp]
  ext i j
  fin_cases i <;> fin_cases j <;> first
    | rfl | exact hq _
    | exact chord 0 | exact chord 1 | exact chord 2 | exact chord 3 | exact chord 4

private theorem constant_on_cycle {α : Type*} (f : Fin 5 → α)
    (h : ∀ i, f i = f (i+1)) (i : Fin 5) : f i = f 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  fin_cases i <;> first | rfl | exact h0.symm | exact (h0.trans h1).symm
                         | exact ((h0.trans h1).trans h2).symm
                         | exact (((h0.trans h1).trans h2).trans h3).symm

/-- Zero certificate diagonal forces a full complementary cycle and an affine square. -/
theorem cycle5_q0_affine_square {d x w : Spec5} (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i)
    (hn : stdCycle5 0 w ≠ 0)
    (hc : chordCycle5 d x * stdCycle5 0 w = stdCycle5 0 w * chordCycle5 d x) :
    (∀ i, 0 < w i) ∧ ∃ k c : ℝ, 0 < k ∧ chordCycle5 d x = k • (stdCycle5 0 w)^2 + c • 1 := by
  obtain ⟨h1,h2⟩ := cycle5_commutator_equations hc
  have eq (i : Fin 5) : x (i-2)*w (i+1) = x (i+2)*w (i-2) := by
    simpa [sub_eq_zero] using h2 i
  have iff0 (i : Fin 5) : w (i+1) = 0 ↔ w (i-2) = 0 := by
    simpa [(hx (i-2)).ne', (hx (i+2)).ne'] using (congrArg (· = 0) (eq i)).to_iff
  have all0 (i : Fin 5) : w i = 0 ↔ w 0 = 0 := by
    have a : w 1 = 0 ↔ w 3 = 0 := iff0 0
    have b : w 2 = 0 ↔ w 4 = 0 := iff0 1
    have c : w 3 = 0 ↔ w 0 = 0 := iff0 2
    have e : w 0 = 0 ↔ w 2 = 0 := iff0 4
    fin_cases i <;> first | rfl | exact a.trans c | exact e.symm | exact c | exact b.symm.trans e.symm
  have hpos (i : Fin 5) : 0 < w i := by
    apply lt_of_le_of_ne (hw i)
    intro h
    have hz (j : Fin 5) := (all0 j).2 ((all0 i).1 h.symm)
    apply hn
    ext j l
    fin_cases j <;> fin_cases l <;> first | rfl | exact hz _
  let ratio (i : Fin 5) := x i / (w (i-1)*w i)
  have hr (i : Fin 5) : ratio i = ratio (i+1) := by
    have h : x (i+1)*w (i-1) = x i*w (i+1) := by
      fin_cases i <;> first | exact eq 0 | exact eq 1 | exact eq 2 | exact eq 3 | exact eq 4
    have hpred : i+1-1 = i := add_sub_cancel_right i 1
    dsimp only [ratio]
    rw [hpred]
    apply (div_eq_div_iff (mul_ne_zero (hpos _).ne' (hpos _).ne')
      (mul_ne_zero (hpos _).ne' (hpos _).ne')).2
    linear_combination - w i * h
  let k := ratio 0
  have hk : 0 < k := div_pos (hx _) (mul_pos (hpos _) (hpos _))
  have hxe (i : Fin 5) : x i = k * (w (i-1)*w i) :=
    (div_eq_iff (mul_ne_zero (hpos _).ne' (hpos _).ne')).1 (constant_on_cycle ratio hr i)
  let δ (i : Fin 5) := d i - k*(w (i-1)^2 + w i^2)
  have hδ (i : Fin 5) : δ i = δ (i+1) := by
    have h := h1 i
    rw [hxe (i+1), hxe i] at h
    dsimp [δ]
    apply mul_right_cancel₀ (hpos i).ne'
    simp only [add_sub_cancel_right] at h ⊢
    linear_combination h
  refine ⟨hpos,k,δ 0,hk,?_⟩
  have hd (i : Fin 5) : d i = k*(w (i-1)^2 + w i^2) + δ 0 := by
    have h := constant_on_cycle δ hδ i
    dsimp only [δ] at h ⊢
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chordCycle5, stdCycle5, cycle5, sq, hxe, hd, show -(1 : Fin 5) = 4 from rfl, hk.ne'] <;> ring

def cycleSquareSum (w : Spec5) := ∑ i, w i^2
def cycleMatchingSum (w : Spec5) := ∑ i, w i^2 * w (i+2)^2
def cycleWeightProduct (w : Spec5) := ∏ i, w i

theorem cycle5_q0_charpoly (w : Spec5) :
    (stdCycle5 0 w).charpoly = X^5 - C (cycleSquareSum w)*X^3 + C (cycleMatchingSum w)*X -
      C (2*cycleWeightProduct w) := by
  rw [Matrix.charpoly, show (stdCycle5 0 w).charmatrix =
      cycle5 X X X X X (-C (w 0)) (-C (w 1)) (-C (w 2)) (-C (w 3)) (-C (w 4)) by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.charmatrix, Matrix.scalar, Matrix.diagonal, stdCycle5, cycle5]]
  rw [det_cycle5]
  simp [cycleSquareSum, cycleMatchingSum, cycleWeightProduct, Fin.sum_univ_succ, Fin.prod_univ_succ]
  norm_num only [map_ofNat]
  ring

theorem cycle5_q0_cayley_hamilton (w : Spec5) :
    let Y := stdCycle5 0 w
    (2*cycleWeightProduct w) • Y = (Y^2)^3 - cycleSquareSum w • (Y^2)^2 +
      cycleMatchingSum w • Y^2 := by
  intro Y
  have h := Matrix.aeval_self_charpoly Y
  rw [show Y.charpoly = _ from cycle5_q0_charpoly w] at h
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul] at h
  have e := congrArg (· * Y) h
  simp only [sub_mul, add_mul, zero_mul, Matrix.smul_mul, one_mul, ← pow_succ, ← pow_mul] at e ⊢
  simpa only [← smul_smul, sq, smul_eq_mul, ← pow_mul] using (sub_eq_zero.mp e).symm

/-- Cayley–Hamilton recovers the certificate even when the spectrum is repeated. -/
theorem cycle5_q0_commutant {w : Spec5} (hw : ∀ i, 0 < w i) {M T : Mat} {k c : ℝ}
    (hk : 0 < k) (hm : M = k • (stdCycle5 0 w)^2 + c • 1) (ht : Commute T M) :
    Commute T (stdCycle5 0 w) := by
  let Y := stdCycle5 0 w
  have hs : Commute T (Y^2) := by
    apply (Commute.smul_right_iff₀ hk.ne').mp
    have h := ht.sub_right ((Commute.one_right T).smul_right c)
    simpa [hm, Y] using h
  apply (Commute.smul_right_iff₀ (show 2*cycleWeightProduct w ≠ 0 from
    mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr (fun i _ => (hw i).ne')))).mp
  rw [cycle5_q0_cayley_hamilton]
  exact ((hs.pow_right 3).sub_right ((hs.pow_right 2).smul_right _)).add_right (hs.smul_right _)

/-- The adjoint kernel on the zero positions is one-dimensional. The support
condition on the diagonal is used only to kill the constant diagonal. -/
theorem cycle5_q0_kernel {d x w : Spec5} (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < w i)
    (ht : 0 < (chordCycle5 d x).trace) {k c : ℝ} (hk : 0 < k)
    (hm : chordCycle5 d x = k • (stdCycle5 0 w)^2 + c • 1)
    (T : Mat) (hs : T.IsSymm) (hz : ∀ i j, chordCycle5 d x i j ≠ 0 → T i j = 0)
    (ha : ∀ L, IsSkew5 L → (T * (chordCycle5 d x * L - L * chordCycle5 d x)).trace = 0) :
    ∃ t : ℝ, T = t • stdCycle5 0 w := by
  have hsym : (chordCycle5 d x).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hcomm := cycle5_q0_commutant hw hk hm (commuting_of_annihilates hsym hs ha).symm
  let q (i : Fin 5) := T i i
  let v (i : Fin 5) := T i (i+1)
  have hT : T = stdCycle5 q v := cycle5_certificate_shape (d := d) hx hs (fun i j =>
    by by_cases h : chordCycle5 d x i j = 0 <;> simp [h, hz i j])
  change T * stdCycle5 0 w = stdCycle5 0 w * T at hcomm
  rw [hT] at hcomm
  have hd (i : Fin 5) : q i = q (i+1) := by
    have h := congrArg (fun M : Mat => M i (i+1)) hcomm
    have left : (stdCycle5 q v * stdCycle5 0 w) i (i+1) = q i*w i := by
      fin_cases i <;> simp [stdCycle5,cycle5,Matrix.mul_apply,Fin.sum_univ_succ]
    have right : (stdCycle5 0 w * stdCycle5 q v) i (i+1) = w i*q (i+1) := by
      fin_cases i <;> simp [stdCycle5,cycle5,Matrix.mul_apply,Fin.sum_univ_succ]
    exact mul_right_cancel₀ (hw i).ne' (left.symm.trans (h.trans (right.trans (mul_comm ..))))
  have he (i : Fin 5) : v i / w i = v (i+1) / w (i+1) := by
    apply (div_eq_div_iff (hw _).ne' (hw _).ne').2
    have h := congrArg (fun M : Mat => M i (i+2)) hcomm
    fin_cases i <;> simp [stdCycle5, cycle5, Matrix.mul_apply, Fin.sum_univ_succ] at h ⊢ <;>
      linear_combination h
  have hn : ∃ i, d i ≠ 0 := by
    by_contra! h
    simp [Matrix.trace, chordCycle5, Fin.sum_univ_succ, h] at ht
  obtain ⟨j,hj⟩ := hn
  have hdiag (i : Fin 5) : chordCycle5 d x i i = d i := by fin_cases i <;> rfl
  have hj0 : q j = 0 := hz j j (by rwa [hdiag])
  have hq i : q i = 0 :=
    (constant_on_cycle q hd i).trans ((constant_on_cycle q hd j).symm.trans hj0)
  let t := v 0 / w 0
  have hv i : v i = t * w i := (div_eq_iff (hw i).ne').1
    (constant_on_cycle (fun i => v i / w i) he i)
  refine ⟨t,?_⟩
  rw [hT]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stdCycle5, cycle5, hq, hv]

private def plane01 : Matrix (Fin 4) (Fin 2) ℝ := !![1,0; 1,1; 0,1; 0,0]
private def plane12 : Matrix (Fin 4) (Fin 2) ℝ := !![0,0; 1,0; 1,1; 0,1]

/-- Two overlapping planes suffice to find a negative minor everywhere on
the positive cone. Which plane to use depends only on the order of b and d. -/
theorem q0Principal_indefinite_plane {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    ∃ B : Matrix (Fin 4) (Fin 2) ℝ, (Bᵀ * q0Principal a b c d e * B).det < 0 := by
  by_cases h : d ≤ b
  · refine ⟨plane01,?_⟩
    have eq : (plane01ᵀ * q0Principal a b c d e * plane01).det =
        -4*e^2*(a*(b-d)+c*d)/(b*c) := by
      rw [Matrix.det_fin_two]
      simp [plane01, q0Principal, q0S, q0Diag, q0Edge, Matrix.mul_apply, Fin.sum_univ_succ]
      field_simp [ha.ne',hb.ne',hc.ne',hd.ne',he.ne']
      ring
    rw [eq]
    have hp := add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sub_nonneg.mpr h)) (mul_pos hc hd)
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos he)) hp) (mul_pos hb hc)
  · refine ⟨plane12,?_⟩
    have eq : (plane12ᵀ * q0Principal a b c d e * plane12).det =
        -4*a^2*(b*c+e*(d-b))/(c*d) := by
      rw [Matrix.det_fin_two]
      simp [plane12, q0Principal, q0S, q0Diag, q0Edge, Matrix.mul_apply, Fin.sum_univ_succ]
      field_simp [ha.ne',hb.ne',hc.ne',hd.ne',he.ne']
      ring
    rw [eq]
    have hp := add_pos (mul_pos hb hc) (mul_pos he (sub_pos.mpr (lt_of_not_ge h)))
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos ha)) hp) (mul_pos hc hd)

/-- The ordered middle eigenvalues have opposite signs, so the positive and
negative indices of the four-dimensional restriction are both two. -/
theorem q0Principal_inertia {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    ∃ H : (q0Principal a b c d e).IsHermitian,
      0 < H.eigenvalues₀ 1 ∧ H.eigenvalues₀ 2 < 0 := by
  let A := q0Principal a b c d e
  have H : A.IsHermitian := isHermitian_iff_isSymm.mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl)
  obtain ⟨B,hB⟩ := q0Principal_indefinite_plane ha hb hc hd he
  let k := finCongr (Fintype.card_fin 4).symm
  let e₄ : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := Fintype.equivOfCardEq (Fintype.card_fin 4)
  let π := k.trans e₄
  let mu (i : Fin 4) := H.eigenvalues₀ (k i)
  have hm : Antitone mu := H.eigenvalues₀_antitone.comp_monotone (fun _ _ hij => hij)
  have hev (i) : H.eigenvalues (π i) = mu i := by
    change H.eigenvalues₀ (e₄.symm (e₄ (k i))) = _
    simp [mu]
  have hdet := q0_principal_minor_pos a b c d e ha hb hc hd he
  have hprod : 0 < ∏ i, mu i := by
    rw [Fintype.prod_equiv π mu H.eigenvalues (fun i => (hev i).symm)]
    exact (show A.det = ∏ i, H.eigenvalues i from H.det_eq_prod_eigenvalues) ▸ hdet
  have hmin : mu 3 < 0 := by
    by_contra! h
    have hp : A.PosSemidef := H.posSemidef_iff_eigenvalues_nonneg.mpr (by
      intro i
      obtain ⟨j,rfl⟩ := π.surjective i
      rw [hev]
      exact h.trans (hm (Fin.le_last j)))
    exact hB.not_ge (by simpa using (hp.conjTranspose_mul_mul_same B).det_nonneg)
  have hmax : 0 < mu 0 := by
    by_contra! h
    have hdiag : (diagonal (fun i => -H.eigenvalues i)).PosSemidef := PosSemidef.diagonal (by
      intro i
      obtain ⟨j,rfl⟩ := π.surjective i
      change 0 ≤ -H.eigenvalues (π j)
      rw [hev]
      exact neg_nonneg.mpr ((hm (Fin.zero_le j)).trans h))
    have hneg : (-A).PosSemidef := by
      have hrep := H.spectral_theorem
      rw [hrep]
      simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, ← Matrix.diagonal_neg, Pi.neg_def] using
        hdiag.mul_mul_conjTranspose_same (H.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ)
    have := (hneg.conjTranspose_mul_mul_same B).det_nonneg
    exact hB.not_ge (by simpa [Matrix.det_neg] using this)
  have hp : 0 < (mu 0 * mu 3) * (mu 1 * mu 2) := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] at hprod
    change 0 < mu 0 * (mu 1 * (mu 2 * mu 3)) at hprod
    nlinarith only [hprod]
  have hmid := neg_of_mul_pos_right hp (mul_neg_of_pos_of_neg hmax hmin).le
  rcases mul_neg_iff.mp hmid with h | h
  · exact ⟨H,h.1,h.2⟩
  · exact False.elim ((hm (show (1 : Fin 4) ≤ 2 by decide)).not_gt (h.1.trans h.2))

namespace Q0Direction

def r (P : Spec5) (R : ℝ) : Spec5 :=
  ![R, R+P 0-P 1+P 3-P 4, R-P 2+P 3, R+P 0-P 1, R+P 0-P 2+P 3-P 4]

def D (z P : Spec5) (R : ℝ) (i : Fin 5) : ℝ :=
  z i*z (i+1)*r P R (i+1) - z (i-2)*z (i-1)*r P R (i-1)

/-- Numerator of the alternating sum defining t, with common denominator 2 W². -/
def alternating (w P : Spec5) (i : Fin 5) : ℝ :=
  let u (j : Fin 5) := P j*w (j+2)^2*w (j+3)^2*w (j+4)^2
  u i-u (i+1)+u (i+2)-u (i+3)+u (i+4)

def skew (u v : Spec5) : Mat :=
  !![0,u 0,v 1,-v 4,-u 4; -u 0,0,u 1,v 2,-v 0;
    -v 1,-u 1,0,u 2,v 3; v 4,-v 2,-u 2,0,u 3; u 4,v 0,-v 3,-u 3,0]

/-- A denominator-free positive multiple (2 W²) of the manuscript direction. -/
def numerator (w P : Spec5) (R : ℝ) : Mat :=
  skew (fun i => w i * alternating w P i)
    (fun i => 2*cycleWeightProduct w*w (i-1)*w i*r P R i)

noncomputable def K (w P : Spec5) (R : ℝ) : Mat :=
  (2*cycleWeightProduct w^2)⁻¹ • numerator w P R

theorem skew_isSkew (u v : Spec5) : IsSkew5 (skew u v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew]

theorem K_isSkew (w P : Spec5) (R : ℝ) : IsSkew5 (K w P R) := by
  change (K w P R)ᵀ = -K w P R
  have h : (numerator w P R)ᵀ = -numerator w P R := skew_isSkew _ _
  simp only [K, transpose_smul, h, smul_neg]

set_option maxHeartbeats 4000000 in
/-- Entries of the commutator before dividing by 2 W². -/
theorem numerator_tangent (w P : Spec5) (R : ℝ) :
    let Y := stdCycle5 0 w
    let H := numerator w P R * Y^2 - Y^2 * numerator w P R
    (∀ i, H i (i+1) = 0) ∧ (∀ i, H i i = 4*cycleWeightProduct w*D (fun j => w j^2) P R i) := by
  dsimp only
  constructor <;> intro i <;> fin_cases i <;>
    simp [numerator,skew,alternating,D,r,cycleWeightProduct, Fin.prod_univ_succ,
      stdCycle5,cycle5,pow_two,
      show -(1 : Fin 5) = 4 from rfl,show -(2 : Fin 5) = 3 from rfl] <;> ring

theorem K_tangent (w P : Spec5) (R : ℝ) (hw : ∀ i, 0 < w i) :
    let Y := stdCycle5 0 w
    let H := K w P R * Y^2 - Y^2 * K w P R
    (∀ i, H i (i+1) = 0) ∧ (∀ i, H i i = 2*D (fun j => w j^2) P R i / cycleWeightProduct w) := by
  dsimp only
  obtain ⟨he,hd⟩ := numerator_tangent w P R
  have hW : cycleWeightProduct w ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (hw i).ne')
  simp only [K, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.smul_apply, smul_eq_mul]
  constructor
  · intro i
    rw [he, mul_zero]
  · intro i
    rw [hd]
    field_simp
    ring


private def scaledForm (z P : Spec5) : ℝ :=
  let W₂ := ∏ i, z i
  ∑ i, let a := z i; let b := z (i+1); let c := z (i+2)
       let d := z (i+3); let e := z (i+4)
       let diag := W₂*(a+b+c-d+e)+(c*d*e)^2
       let edge := -W₂*(a+b+c)-a*c*(d*e)^2
       diag*P i^2 + 2*edge*P i*P (i+1) + 2*W₂*(b+c)*P i*P (i+2)

set_option maxHeartbeats 4000000 in
private theorem scaledForm_eq (z P : Spec5) (hz : ∀ i, 0 < z i) :
    scaledForm z P = (∏ i, z i) * (P ⬝ᵥ (q0S (z 0) (z 1) (z 2) (z 3) (z 4) *ᵥ P)) := by
  simp [scaledForm, q0S, q0Diag, q0Edge, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    Fin.prod_univ_succ]
  field_simp [(hz 0).ne',(hz 1).ne',(hz 2).ne',(hz 3).ne',(hz 4).ne']
  ring

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
private theorem numerator_trace (w P : Spec5) (R : ℝ) :
    let Y := stdCycle5 0 w
    let N := numerator w P R
    let L := N*Y-Y*N
    (Y*L^2).trace = 8*cycleWeightProduct w*scaledForm (fun i => w i^2) P := by
  dsimp only
  simp [Matrix.trace, stdCycle5,cycle5,numerator,skew,alternating,r,scaledForm,cycleWeightProduct,
    pow_two, Fin.prod_univ_succ, Fin.sum_univ_succ,
    show -(1 : Fin 5) = 4 from rfl]
  ring

theorem trace_form (w P : Spec5) (R : ℝ) (hw : ∀ i, 0 < w i) :
    let Y := stdCycle5 0 w
    let K' := K w P R
    ((Y^2*K'-K'*Y^2)*(Y*K'-K'*Y)).trace =
      4/cycleWeightProduct w *
      (P ⬝ᵥ (q0S (w 0^2) (w 1^2) (w 2^2) (w 3^2) (w 4^2) *ᵥ P)) := by
  intro Y K'
  let N := numerator w P R
  let L := N*Y-Y*N
  let W := cycleWeightProduct w
  have hW : W ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (hw i).ne')
  have hform := numerator_trace w P R
  rw [scaledForm_eq _ _ (fun i => sq_pos_of_pos (hw i)), Finset.prod_pow] at hform
  change (Y*L^2).trace = 8*W*(W^2*_) at hform
  have hA : Y^2*N-N*Y^2 = -(Y*L+L*Y) := by dsimp [L]; noncomm_ring
  have hG : Y*N-N*Y = -L := by dsimp [L]; abel
  have htr : ((Y*L+L*Y)*L).trace = 2*(Y*L^2).trace := by
    rw [add_mul, trace_add, ← Matrix.trace_mul_cycle Y L L, Matrix.mul_assoc, sq, two_mul]
  change ((Y^2*((2*W^2)⁻¹ • N)-((2*W^2)⁻¹ • N)*Y^2)*
      (Y*((2*W^2)⁻¹ • N)-((2*W^2)⁻¹ • N)*Y)).trace = _
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hA, hG, neg_mul_neg,
    trace_smul, smul_eq_mul, htr, hform]
  change _ = 4/W*_
  field_simp
  ring


private def pad : (Fin 4 → ℝ) →ₗ[ℝ] Spec5 where
  toFun v := ![v 0,v 1,v 2,v 3,0]
  map_add' a b := by funext i; fin_cases i <;> simp
  map_smul' s v := by funext i; fin_cases i <;> simp

noncomputable def formMatrix (z : Spec5) := q0S (z 0) (z 1) (z 2) (z 3) (z 4)

private theorem one_constraint (f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) : ∃ v ≠ 0, f v = 0 := by
  by_contra! h
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hn
    exact h x hn hx)
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  norm_num at hdim

/-- A single homogeneous equation still leaves a strictly negative direction. -/
theorem negative_under_one_constraint (z : Spec5) (hz : ∀ i, 0 < z i)
    (f : Spec5 →ₗ[ℝ] ℝ) : ∃ P, f P = 0 ∧ P ⬝ᵥ (formMatrix z *ᵥ P) < 0 := by
  let A := q0Principal (z 0) (z 1) (z 2) (z 3) (z 4)
  obtain ⟨H,_,hn⟩ := q0Principal_inertia (hz 0) (hz 1) (hz 2) (hz 3) (hz 4)
  let U : Matrix (Fin 4) (Fin 4) ℝ := H.eigenvectorUnitary
  let π : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := Fintype.equivOfCardEq (Fintype.card_fin 4)
  let j : Fin 2 → Fin 4 := fun i => π (![2,3] i)
  have hj : Function.Injective j := π.injective.comp (by decide : Function.Injective
    (![2,3] : Fin 2 → Fin (Fintype.card (Fin 4))))
  have hneg (i : Fin 2) : H.eigenvalues (j i) < 0 := by
    change H.eigenvalues₀ (π.symm (π _)) < 0
    rw [Equiv.symm_apply_apply]
    fin_cases i
    · exact hn
    · exact (H.eigenvalues₀_antitone (show (2 : Fin (Fintype.card (Fin 4))) ≤ 3 by decide)).trans_lt hn
  let B := U.submatrix id j
  have hU : Uᵀ * A * U = diagonal H.eigenvalues := by
    simpa [U,Unitary.conjStarAlgAut_star_apply,star_eq_conjTranspose] using H.conjStarAlgAut_star_eigenvectorUnitary
  have hB : Bᵀ*A*B = diagonal (H.eigenvalues ∘ j) := by
    have h := congrArg (fun N : Matrix (Fin 4) (Fin 4) ℝ => N.submatrix j j) hU
    rw [submatrix_mul _ _ j id j Function.bijective_id,
      submatrix_mul _ _ j id id Function.bijective_id, submatrix_diagonal _ _ hj] at h
    exact h
  obtain ⟨v,hv,hf⟩ := one_constraint (f.comp (pad.comp B.mulVecLin))
  let u := B *ᵥ v
  refine ⟨pad u,hf,?_⟩
  have hpad : (pad u) ⬝ᵥ (formMatrix z *ᵥ pad u) = u ⬝ᵥ (A *ᵥ u) := by
    simp [pad,formMatrix,A,q0Principal,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  rw [hpad]
  have hconj : v ⬝ᵥ ((Bᵀ*A*B)*ᵥ v) = u ⬝ᵥ (A *ᵥ u) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [← hconj,hB]
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! h
    apply hv
    funext i
    fin_cases i <;> first | exact h.1 | exact h.2
  simp only [dotProduct,mulVec_diagonal,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
    Function.comp_apply]
  change v 0 * (H.eigenvalues (j 0) * v 0) + v 1 * (H.eigenvalues (j 1) * v 1) < 0
  rcases hv' with h | h
  · nlinarith only [mul_neg_of_neg_of_pos (hneg 0) (sq_pos_of_ne_zero h),
      mul_nonpos_of_nonpos_of_nonneg (hneg 1).le (sq_nonneg (v 1))]
  · nlinarith only [mul_neg_of_neg_of_pos (hneg 1) (sq_pos_of_ne_zero h),
      mul_nonpos_of_nonpos_of_nonneg (hneg 0).le (sq_nonneg (v 0))]

def Dmap (z : Spec5) (i : Fin 5) : Spec5 × ℝ →ₗ[ℝ] ℝ where
  toFun v := D z v.1 v.2 i
  map_add' u v := by
    fin_cases i <;> simp [D,r] <;> ring
  map_smul' s u := by
    fin_cases i <;> simp [D,r] <;> ring

private def Pmap (z : Spec5) (i : Fin 5) := (Dmap z i).comp (LinearMap.inl ℝ Spec5 ℝ)

private theorem Dsplit (z P : Spec5) (R : ℝ) (i : Fin 5) :
    D z P R i = Pmap z i P + D z 0 1 i * R := by
  change Dmap z i (P,R) = Dmap z i (P,0) + Dmap z i (0,1)*R
  rw [show (P,R) = (P,0)+R • ((0,1) : Spec5 × ℝ) by simp, map_add,map_smul]
  simp [mul_comm]

def Feasible (z d : Spec5) : Prop :=
  ∃ P R, (∀ i, d i = 0 → D z P R i = 0) ∧ P ⬝ᵥ (formMatrix z *ᵥ P) < 0

theorem feasible_single {z d : Spec5} (hz : ∀ i, 0 < z i) (j : Fin 5)
    (hs : ∀ i, d i = 0 → i = j) : Feasible z d := by
  obtain ⟨P,hp,hn⟩ := negative_under_one_constraint z hz (Pmap z j)
  exact ⟨P,0,fun i hi => by rw [hs i hi]; exact hp,hn⟩

private theorem feasible_two_aux {z d : Spec5} (hz : ∀ i, 0 < z i) (i j : Fin 5)
    (hs : ∀ l, d l = 0 → l = i ∨ l = j) (hi : D z 0 1 i ≠ 0) : Feasible z d := by
  let A := D z 0 1 i
  let B := D z 0 1 j
  let f := A • Pmap z j - B • Pmap z i
  obtain ⟨P,hp,hn⟩ := negative_under_one_constraint z hz f
  change A * Pmap z j P - B * Pmap z i P = 0 at hp
  refine ⟨P,-Pmap z i P/A,?_,hn⟩
  intro l hl
  rcases hs l hl with rfl | rfl
  · rw [Dsplit]
    change _ + A * _ = 0
    field_simp [show A ≠ 0 from hi]
    ring
  · rw [Dsplit]
    change _ + B * _ = 0
    field_simp [show A ≠ 0 from hi]
    linear_combination hp

theorem feasible_two {z d : Spec5} (hz : ∀ i, 0 < z i) (i j : Fin 5)
    (hs : ∀ l, d l = 0 → l = i ∨ l = j) (hR : D z 0 1 i ≠ 0 ∨ D z 0 1 j ≠ 0) :
    Feasible z d :=
  hR.elim (feasible_two_aux hz i j hs) (feasible_two_aux hz j i (fun l hl => (hs l hl).symm))


private theorem feasible_plane {z d u v : Spec5} {r₁ r₂ : ℝ}
    (hdet : (q0Plane (formMatrix z) u v).det < 0)
    (h1 : ∀ i, d i = 0 → D z u r₁ i = 0)
    (h2 : ∀ i, d i = 0 → D z v r₂ i = 0) : Feasible z d := by
  let A := formMatrix z
  have hsym : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hcross : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    rw [dotProduct_mulVec, ← vecMul_transpose A u, hsym.eq, dotProduct_comm]
  have hs : (q0Plane A u v).IsHermitian := isHermitian_iff_isSymm.mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact hcross | exact hcross.symm)
  have hn : ∃ t : Fin 2 → ℝ, t ⬝ᵥ (q0Plane A u v *ᵥ t) < 0 := by
    by_contra! h
    exact hdet.not_ge ((PosSemidef.of_dotProduct_mulVec_nonneg hs (by simpa using h)).det_nonneg)
  obtain ⟨t,ht⟩ := hn
  refine ⟨t 0 • u + t 1 • v,t 0*r₁+t 1*r₂,?_,?_⟩
  · intro i hi
    change Dmap z i (t 0 • (u,r₁) + t 1 • (v,r₂)) = 0
    rw [map_add,map_smul,map_smul]
    change t 0*D z u r₁ i + t 1*D z v r₂ i = 0
    simp [h1 i hi,h2 i hi]
  · change (t 0 • u + t 1 • v) ⬝ᵥ (A *ᵥ (t 0 • u + t 1 • v)) < 0
    simp only [mulVec_add,mulVec_smul,dotProduct_add,add_dotProduct,
      smul_dotProduct,dotProduct_smul,smul_eq_mul]
    have eval₂ (B : Matrix (Fin 2) (Fin 2) ℝ) :
        t ⬝ᵥ (B *ᵥ t) = t 0*(B 0 0*t 0+B 0 1*t 1)+t 1*(B 1 0*t 0+B 1 1*t 1) := by
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    rw [eval₂] at ht
    dsimp only [q0Plane, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at ht
    linarith only [ht]

theorem feasible_02 {a e : ℝ} {d : Spec5} (he : 0 < e) (ha : e < a)
    (hs : ∀ i, d i = 0 → i = 0 ∨ i = 2) : Feasible ![a,a,e,a^2/e,e] d := by
  apply feasible_plane (z := ![a,a,e,a^2/e,e]) (d := d) (r₁ := 0) (r₂ := 0) (q0_exception_02_neg a e he ha)
  all_goals
    intro i hi
    rcases hs i hi with rfl | rfl <;>
      simp [D,r,show -(1 : Fin 5) = 4 from rfl,show -(2 : Fin 5) = 3 from rfl] <;> field_simp [he.ne'] <;> ring

theorem feasible_012 {a b t : ℝ} {d : Spec5} (ha : 0 < a) (hb : 0 < b) (hat : a < t) (hbt : b < t)
    (hs : ∀ i, d i = 0 → i = 0 ∨ i = 1 ∨ i = 2) : Feasible ![a,b,a,t,b] d := by
  apply feasible_plane (z := ![a,b,a,t,b]) (d := d) (r₁ := 0) (r₂ := 1) (q0_exception_012_neg a b t ha hb hat hbt)
  all_goals
    intro i hi
    rcases hs i hi with rfl | rfl | rfl <;>
      simp [D,r,show -(1 : Fin 5) = 4 from rfl,show -(2 : Fin 5) = 3 from rfl] <;> field_simp [(sub_neg.mpr hbt).ne] <;> ring

theorem feasible_013 {a b c : ℝ} {d : Spec5} (ha : 0 < a) (hac : a < c) (hcb : c < b)
    (hs : ∀ i, d i = 0 → i = 0 ∨ i = 1 ∨ i = 3) : Feasible ![a,b,c,a+b-c,b] d := by
  apply feasible_plane (z := ![a,b,c,a+b-c,b]) (d := d) (r₁ := 0) (r₂ := 0) (q0_exception_013_neg a b c ha hac hcb)
  all_goals
    intro i hi
    rcases hs i hi with rfl | rfl | rfl <;>
      simp [D,r,show -(1 : Fin 5) = 4 from rfl,show -(2 : Fin 5) = 3 from rfl]

theorem feasible_0123 {a b : ℝ} {d : Spec5} (ha : 0 < a) (hab : a < b)
    (hs : ∀ i, d i = 0 → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) : Feasible ![a,b,a,b,b] d := by
  apply feasible_plane (z := ![a,b,a,b,b]) (d := d) (r₁ := 0) (r₂ := 1) (q0_exception_0123_neg a b ha hab)
  all_goals
    intro i hi
    rcases hs i hi with rfl | rfl | rfl | rfl <;>
      simp [D,r,show -(1 : Fin 5) = 4 from rfl,show -(2 : Fin 5) = 3 from rfl] <;> field_simp [(ha.trans hab).ne'] <;> ring


def canonical (s : Finset (Fin 5)) : Prop :=
  s = ∅ ∨ s = {0} ∨ s = {0,1} ∨ s = {0,2} ∨ s = {0,1,2} ∨
  s = {0,1,3} ∨ s = {0,1,2,3} ∨ s = Finset.univ

/-- Every subset of the pentagon belongs to one of the eight rotation orbits. -/
theorem rotate_to_canonical (d : Spec5) :
    ∃ k : Fin 5, canonical (Finset.univ.filter (fun i => d (rotation5 k i) = 0)) := by
  classical
  have h : ∀ s : Finset (Fin 5), ∃ k : Fin 5,
      canonical (Finset.univ.filter (fun i => rotation5 k i ∈ s)) := by
    unfold canonical
    decide
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using h (Finset.univ.filter (fun i => d i = 0))

private theorem canonical_feasible_explicit {a b c l e k t : ℝ} {d : Spec5} {s : Finset (Fin 5)}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : 0 < l) (he : 0 < e) (hk : 0 < k)
    (hd : ∀ i, 0 ≤ d i) (hn : ∃ i, d i ≠ 0)
    (hs : ∀ i, d i = 0 ↔ i ∈ s) (hcan : canonical s)
    (hdiag : ∀ i : Fin 5, d i = k*(![a,b,c,l,e] (i-1) + ![a,b,c,l,e] i)+t) :
    Feasible ![a,b,c,l,e] d := by
  let z := ![a,b,c,l,e]
  have hz (i) : 0 < z i := by fin_cases i <;> assumption
  have eqs (i : Fin 5) (h₀ : 0 ∈ s) (hi : i ∈ s) : z (i-1)+z i = e+a := by
    apply mul_left_cancel₀ hk.ne'
    have hi0 := (hs i).2 hi
    have h00 := (hs 0).2 h₀
    rw [hdiag] at hi0 h00
    change k*(z (i-1)+z i)+t = 0 at hi0
    change k*(e+a)+t = 0 at h00
    linarith
  have lts (i : Fin 5) (h₀ : 0 ∈ s) (hi : i ∉ s) : e+a < z (i-1)+z i := by
    apply (mul_lt_mul_iff_right₀ hk).mp
    have hip := lt_of_le_of_ne (hd i) (Ne.symm (fun h => hi ((hs i).1 h)))
    have h00 := (hs 0).2 h₀
    rw [hdiag] at hip h00
    change 0 < k*(z (i-1)+z i)+t at hip
    change k*(e+a)+t = 0 at h00
    linarith
  rcases hcan with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact feasible_single hz 0 (fun i hi => False.elim (Finset.notMem_empty i ((hs i).1 hi)))
  · exact feasible_single hz 0 (by simpa using fun i => (hs i).1)
  · have E : a+b = e+a := eqs 1 (by decide) (by decide)
    have H : e+a < l+e := lts 4 (by decide) (by decide)
    have heq : e = b := by linarith
    refine feasible_two hz 0 1 (by simpa using fun i => (hs i).1) (Or.inl ?_)
    change a*b*(_ : ℝ)-l*e*_ ≠ 0
    simp [r,heq]
    exact fun h => (ne_of_lt (show a*b < l*b from mul_lt_mul_of_pos_right (by linarith) hb)) (sub_eq_zero.mp h)
  · have E : b+c = e+a := eqs 2 (by decide) (by decide)
    have H : e+a < a+b := lts 1 (by decide) (by decide)
    have sup : ∀ i, d i = 0 → i = 0 ∨ i = 2 := by simpa using fun i => (hs i).1
    by_cases hA : D z 0 1 0 = 0
    · by_cases hB : D z 0 1 2 = 0
      · have A : a*b=l*e := sub_eq_zero.mp (by simpa [D,z,r] using hA)
        have B : c*l=a*b := sub_eq_zero.mp (by simpa [D,z,r] using hB)
        have hce : c = e := mul_right_cancel₀ hl.ne' (by linarith only [A,B])
        have hab : b = a := by linarith
        have hill : l = a^2/e := (eq_div_iff he.ne').2 (by rw [← A,hab]; ring)
        rw [hce,hab,hill]
        exact feasible_02 he (by linarith) sup
      · exact feasible_two hz 0 2 sup (Or.inr hB)
    · exact feasible_two hz 0 2 sup (Or.inl hA)
  · have E : a+b = e+a := eqs 1 (by decide) (by decide)
    have C : b+c = e+a := eqs 2 (by decide) (by decide)
    have L : e+a < c+l := lts 3 (by decide) (by decide)
    have H : e+a < l+e := lts 4 (by decide) (by decide)
    rw [show e=b by linarith,show c=a by linarith]
    exact feasible_012 ha hb (by linarith) (by linarith) (by simpa using fun i => (hs i).1)
  · have E : a+b = e+a := eqs 1 (by decide) (by decide)
    have L : c+l = e+a := eqs 3 (by decide) (by decide)
    have C : e+a < b+c := lts 2 (by decide) (by decide)
    have H : e+a < l+e := lts 4 (by decide) (by decide)
    rw [show e=b by linarith,show l=a+b-c by linarith]
    exact feasible_013 ha (by linarith) (by linarith) (by simpa using fun i => (hs i).1)
  · have E : a+b = e+a := eqs 1 (by decide) (by decide)
    have C : b+c = e+a := eqs 2 (by decide) (by decide)
    have L : c+l = e+a := eqs 3 (by decide) (by decide)
    have H : e+a < l+e := lts 4 (by decide) (by decide)
    rw [show e=b by linarith,show c=a by linarith,show l=b by linarith]
    exact feasible_0123 ha (by linarith) (by simpa using fun i => (hs i).1)
  · obtain ⟨i,hi⟩ := hn
    exact False.elim (hi ((hs i).2 (Finset.mem_univ i)))

theorem canonical_feasible {z d : Spec5} {k t : ℝ} (hz : ∀ i, 0 < z i) (hk : 0 < k)
    (hd : ∀ i, 0 ≤ d i) (hn : ∃ i, d i ≠ 0)
    (hcan : canonical (Finset.univ.filter (fun i => d i = 0)))
    (hdiag : ∀ i, d i = k*(z (i-1)+z i)+t) : Feasible z d := by
  have hv : z = ![z 0,z 1,z 2,z 3,z 4] := by funext i; fin_cases i <;> rfl
  rw [hv]
  exact canonical_feasible_explicit (hz 0) (hz 1) (hz 2) (hz 3) (hz 4) hk hd hn
    (by simp) hcan (by simpa only [← hv] using hdiag)

end Q0Direction

theorem trace_permute (M : Mat) (σ : Equiv.Perm (Fin 5)) :
    (M.submatrix σ σ).trace = M.trace := Fintype.sum_equiv σ _ _ (fun _ => rfl)

theorem HasPositiveConjugate.of_submatrix {M : Mat} (σ : Equiv.Perm (Fin 5))
    (hp : HasPositiveConjugate (M.submatrix σ σ)) : HasPositiveConjugate M := by
  obtain ⟨Q,hQ,hp⟩ := hp
  let π := σ.symm
  refine ⟨Q.submatrix π π,?_,?_⟩
  · change Qᵀ.submatrix π π * Q.submatrix π π = 1
    rw [submatrix_mul_equiv,hQ,submatrix_one_equiv]
  · have eq : M = (M.submatrix σ σ).submatrix π π := by ext i j; simp [π]
    intro i j
    rw [eq]
    change (Qᵀ.submatrix π π * (M.submatrix σ σ).submatrix π π * Q.submatrix π π) i j > 0
    rw [submatrix_mul_equiv,submatrix_mul_equiv]
    exact hp _ _

theorem chordCycle5_rotate (d x : Spec5) (k : Fin 5) :
    (chordCycle5 d x).submatrix (rotation5 k) (rotation5 k) =
      chordCycle5 (d ∘ rotation5 k) (x ∘ rotation5 k) := by
  have entry (d x : Spec5) (i j : Fin 5) : chordCycle5 d x i j =
      if i=j then d i else if i+2=j then x (i+1) else if j+2=i then x (j+1) else 0 := by
    fin_cases i <;> fin_cases j <;> rfl
  ext i j
  simp [Matrix.submatrix_apply,entry,rotation5,add_assoc]

theorem nonzero_permute {M : Mat} (hn : M ≠ 0) (σ : Equiv.Perm (Fin 5)) :
    M.submatrix σ σ ≠ 0 := by
  intro h
  apply hn
  ext i j
  simpa using congrArg (fun T : Mat => T (σ.symm i) (σ.symm j)) h

theorem commute_permute {M Y : Mat} (hc : M*Y = Y*M) (σ : Equiv.Perm (Fin 5)) :
    M.submatrix σ σ * Y.submatrix σ σ = Y.submatrix σ σ * M.submatrix σ σ := by
  rw [submatrix_mul_equiv,submatrix_mul_equiv,hc]

set_option maxHeartbeats 2000000 in
private theorem cycle5_q0_canonical_positive {d x w : Spec5} (hd : ∀ i, 0 ≤ d i)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) (htr : 0 < (chordCycle5 d x).trace)
    (hn : stdCycle5 0 w ≠ 0) (hc : chordCycle5 d x * stdCycle5 0 w = stdCycle5 0 w * chordCycle5 d x)
    (hcan : Q0Direction.canonical (Finset.univ.filter (fun i => d i = 0))) :
    HasPositiveConjugate (chordCycle5 d x) := by
  obtain ⟨hwp,k,c,hk,hm⟩ := cycle5_q0_affine_square hx hw hn hc
  let Y := stdCycle5 0 w
  let M := chordCycle5 d x
  let z (i : Fin 5) := w i^2
  have hdiag (i : Fin 5) : d i = k*(z (i-1)+z i)+c := by
    have h := congrArg (fun A : Mat => A i i) hm
    fin_cases i <;> simp [z,chordCycle5,stdCycle5,cycle5,pow_two,show -(1 : Fin 5) = 4 from rfl] at h ⊢ <;> linear_combination h
  have hsome : ∃ i, d i ≠ 0 := by
    by_contra! he
    simp [Matrix.trace,chordCycle5,Fin.sum_univ_succ,he] at htr
  obtain ⟨P,R,hd0,hneg⟩ := Q0Direction.canonical_feasible (fun i => sq_pos_of_pos (hwp i))
    hk hd hsome hcan hdiag
  let K := Q0Direction.K w P R
  have hsk := Q0Direction.K_isSkew w P R
  have hM : IsSymmNonneg5 M := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i j
      fin_cases i <;> fin_cases j <;> first | exact hd _ | exact (hx _).le | exact le_rfl
  have hcomp (i j : Fin 5) : M i j * Y i j = 0 := by
    fin_cases i <;> fin_cases j <;> simp [M,Y,chordCycle5,stdCycle5,cycle5]
  apply second_order_positivity hM hn (stdCycle5_nonneg (fun _ => le_rfl) hwp) hc hcomp
    (cycle5_q0_kernel hx hwp htr hk hm)
  refine ⟨K,hsk,?_,?_⟩
  · have eq : M*K-K*M = - (k • (K*Y^2-Y^2*K)) := by
      change chordCycle5 d x*K-K*chordCycle5 d x = _
      rw [hm]
      simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_sub]
      dsimp only [Y]
      abel
    let H := K*Y^2-Y^2*K
    have symm : H.IsSymm := by
      change (K*Y^2-Y^2*K)ᵀ = K*Y^2-Y^2*K
      have hs : Yᵀ = Y := (stdCycle5_isSymm ..).eq
      simp [transpose_sub,transpose_pow,hs,show Kᵀ = -K from hsk]
      abel
    obtain ⟨hed,hdg⟩ := Q0Direction.K_tangent w P R hwp
    have diag (i : Fin 5) (h : d i = 0) : H i i = 0 := by
      rw [show H i i = _ from hdg i,hd0 i h, mul_zero,zero_div]
    have rev (i : Fin 5) : H (i+1) i = 0 := (symm.apply i (i+1)).trans (hed i)
    have vanish (i j : Fin 5) (h : M i j = 0) : H i j = 0 := by
      fin_cases i <;> fin_cases j <;> first
        | exact diag _ h | exact hed 0 | exact hed 1 | exact hed 2 | exact hed 3 | exact hed 4
        | exact rev 0 | exact rev 1 | exact rev 2 | exact rev 3 | exact rev 4
        | exact False.elim ((hx _).ne' h)
    ext i j
    by_cases h : M i j = 0
    · simp only [zeroProj_apply,h,ite_true,eq]
      change -(k * H i j) = 0
      simp [vanish i j h]
    · simp [h]
  · have eq : M*K-K*M = k • (Y^2*K-K*Y^2) := by
      change chordCycle5 d x*K-K*chordCycle5 d x = _
      rw [hm]
      simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_sub]
      dsimp only [Y]
      abel
    change ((M*K-K*M)*(Y*K-K*Y)).trace < 0
    rw [eq,Matrix.smul_mul,trace_smul]
    have ht := Q0Direction.trace_form w P R hwp
    exact mul_neg_of_pos_of_neg hk (ht.trans_lt (mul_neg_of_pos_of_neg
      (div_pos (by norm_num) (Finset.prod_pos fun i _ => hwp i)) hneg))

private theorem cycle5_q0_chord_positive {d x : Spec5} {Y : Mat} (hd : ∀ i, 0 ≤ d i)
    (hx : ∀ i, 0 < x i) (ht : 0 < (chordCycle5 d x).trace) (hn : Y ≠ 0)
    (hy : IsSymmNonneg5 Y) (hc : chordCycle5 d x * Y = Y * chordCycle5 d x)
    (hp : ∀ i j, chordCycle5 d x i j * Y i j = 0) (hz : ∀ i, Y i i = 0) :
    HasPositiveConjugate (chordCycle5 d x) := by
  let w (i : Fin 5) := Y i (i+1)
  have hY : Y = stdCycle5 0 w := by
    exact (cycle5_certificate_shape hx hy.1 hp).trans
      (congrArg (fun q => stdCycle5 q w) (show (fun i => Y i i) = (0 : Spec5) from funext hz))
  obtain ⟨k,hcan⟩ := Q0Direction.rotate_to_canonical d
  let σ := rotation5 k
  have hM := chordCycle5_rotate d x k
  have hw : Y.submatrix σ σ = stdCycle5 0 (w ∘ σ) :=
    hY ▸ stdCycle5_rotate 0 w k
  apply HasPositiveConjugate.of_submatrix σ
  rw [hM]
  apply cycle5_q0_canonical_positive (d := d ∘ σ) (x := x ∘ σ) (w := w ∘ σ) (fun i => hd _) (fun i => hx _)
    (fun i => hy.2 _ _) _ _ _ hcan
  · rwa [← hM,trace_permute]
  · rw [← hw]; exact nonzero_permute hn _
  · rw [← hw,← hM]; exact commute_permute hc _

/-- Lemma 5.1. A complementary certificate with zero diagonal gives a strictly
positive orthogonal conjugate at every positive trace. -/
theorem cycle5_q0_positive {d a : Spec5} {M Y : Mat} (hM : M = stdCycle5 d a)
    (hd : ∀ i, 0 ≤ d i) (ha : ∀ i, 0 < a i) (ht : 0 < M.trace) (hn : Y ≠ 0)
    (hy : IsSymmNonneg5 Y) (hc : M*Y = Y*M) (hp : ∀ i j, M i j*Y i j = 0)
    (hz : ∀ i, Y i i = 0) : HasPositiveConjugate M := by
  subst M
  let σ := certificateCycleOrder
  have hM := stdCycle5_certificate_order d a
  apply HasPositiveConjugate.of_submatrix σ
  rw [hM]
  apply cycle5_q0_chord_positive (d := d ∘ certificateCycleOrder) (Y := Y.submatrix σ σ) (fun i => hd _)
    (by intro i; fin_cases i <;> exact ha _) _ (nonzero_permute hn σ)
    ⟨hy.1.submatrix _,fun i j => hy.2 _ _⟩ _ _ (fun i => hz _)
  · rwa [← hM,trace_permute]
  · rw [← hM]; exact commute_permute hc _
  · rw [← hM]; exact fun i j => hp _ _

theorem cycle5_q0_not_extreme {d a : Spec5} {M Y : Mat} {lam : Spec5} (hM : M = stdCycle5 d a)
    (hd : ∀ i, 0 ≤ d i) (ha : ∀ i, 0 < a i) (ht : 0 < M.trace) (hn : Y ≠ 0)
    (hy : IsSymmNonneg5 Y) (hc : M*Y = Y*M) (hp : ∀ i j, M i j*Y i j = 0)
    (hz : ∀ i, Y i i = 0) (hs : HasSpectrum5 M lam) : ¬ IsExtremeSpectrum5 lam := by
  subst M
  exact (cycle5_q0_positive rfl hd ha ht hn hy hc hp hz).not_extreme (stdCycle5_isSymm d a) hs

/-! ## 5.2. One positive certificate diagonal -/

/-- Eliminate the five chord equations after the four equal fluxes have been identified. -/
private theorem q1_chord_elimination (a b c d q f d1 d2 d3 d4 : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hq : 0 < q) (hf : 0 < f)
    (hcomm :
      let M := cycle5 0 d1 d2 d3 d4 a b c d a
      let Y := chordCycle5 ![q,0,0,0,0]
        ![(f+a^2*q)/(a*a), f/(a*b), f/(b*c), f/(c*d), f/(d*a)]
      M*Y = Y*M) : b = d ∧ d1 = d4 ∧ d2 = d3 := by
  have entry (i j : Fin 5) := congrArg (fun T : Mat => T i j) hcomm
  have h02 := entry 0 2
  have h13 := entry 1 3
  have h24 := entry 2 4
  have h30 := entry 3 0
  have h41 := entry 4 1
  simp [cycle5, chordCycle5, Matrix.mul_apply, Fin.sum_univ_succ] at h02 h13 h24 h30 h41
  field_simp [ha.ne', hb.ne', hc.ne', hd.ne'] at h02 h13 h24 h30 h41
  have h2 : d2 = b*(a^2-c^2)/(c*d) := by
    apply (eq_div_iff (mul_ne_zero hc.ne' hd.ne')).2
    linear_combination -h02
  have h3 : d3 = d*(a^2-c^2)/(b*c) := by
    apply (eq_div_iff (mul_ne_zero hb.ne' hc.ne')).2
    linear_combination h30
  have h4 : d4-d1 = a^2*(b^2-d^2)/(b*c*d) := by
    field_simp [hb.ne', hc.ne', hd.ne'] at h2 h3 ⊢
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha.ne') hf.ne')
    linear_combination -a^2*f*d*h3 + a^2*f*b*h2 - b*c*h13 - c*d*h24
  apply q1_forces_reflection a b c d q d1 d2 d3 d4 ha hb hc hd hq h2 h3 h4
  field_simp [hb.ne',hc.ne',hd.ne'] at h4 ⊢
  apply mul_left_cancel₀ (pow_ne_zero 2 ha.ne')
  linear_combination (f+a^2*q)*h4 - h41

/-- One positive diagonal, with the positive position at the origin in matrix-cycle order. -/
private theorem cycle5_q1_origin {d a : Spec5} {Y : Mat} (hd : ∀ i, 0 ≤ d i)
    (ha : ∀ i, 0 < a i) (hy : IsSymmNonneg5 Y)
    (hp : ∀ i j, stdCycle5 d a i j * Y i j = 0)
    (hc : stdCycle5 d a * Y = Y * stdCycle5 d a)
    (hq : 0 < Y 0 0) (hz : ∀ i ≠ 0, Y i i = 0) : IsReflectCycle5 (stdCycle5 d a) := by
  let F := cycleFlux a Y
  have flux := cycle5_flux ha hy.1 hp hc
  have e0 : F 4 - F 0 = a 0^2 * Y 0 0 := by simpa [F, hz 1 (by decide), show -(1 : Fin 5) = 4 from rfl] using flux 0
  have e1 : F 0 = F 1 := by simpa [hz 1 (by decide), hz 2 (by decide), sub_eq_zero] using flux 1
  have e2 : F 1 = F 2 := by simpa [hz 2 (by decide), hz 3 (by decide), sub_eq_zero] using flux 2
  have e3 : F 2 = F 3 := by simpa [hz 3 (by decide), hz 4 (by decide), sub_eq_zero] using flux 3
  have e4 : F 3 - F 4 = a 4^2 * (0 - Y 0 0) := by simpa [hz 4 (by decide)] using flux 4
  have heq : a 0 = a 4 := by
    apply (sq_eq_sq₀ (ha 0).le (ha 4).le).mp
    apply mul_right_cancel₀ hq.ne'
    linarith only [e0,e1,e2,e3,e4]
  have hdiag : d 0 = 0 := (mul_eq_zero.mp (hp 0 0)).resolve_right hq.ne'
  have get (i : Fin 5) : Y i (i+2) = F i / (a i * a (i+1)) :=
    (eq_div_iff (mul_ne_zero (ha _).ne' (ha _).ne')).2 (by unfold F cycleFlux; ring)
  have hY : Y = chordCycle5 ![Y 0 0,0,0,0,0]
      ![(F 0 + a 0^2 * Y 0 0)/(a 0*a 0), F 0/(a 0*a 1), F 0/(a 1*a 2),
        F 0/(a 2*a 3), F 0/(a 3*a 0)] := by
    calc
      Y = _ := cycle5_certificate_chords ha hy.1 hp
      _ = _ := by
        have hqv : (fun i => Y i i) = ![Y 0 0,0,0,0,0] := by
          funext i
          fin_cases i <;> first | rfl | exact hz _ (by decide)
        rw [hqv]
        congr 1
        funext i
        fin_cases i
        · change Y 4 1 = _
          rw [show Y 4 1 = _ from get 4, show F 4 = F 0+a 0^2*Y 0 0 by linarith, ← heq]
          rfl
        · exact get 0
        · exact (get 1).trans (by rw [← e1]; rfl)
        · exact (get 2).trans (by rw [← e2, ← e1]; rfl)
        · exact (get 3).trans (by change F 3/(a 3*a 4) = _; rw [← e3, ← e2, ← e1, ← heq]; rfl)
  have hM : stdCycle5 d a = cycle5 0 (d 1) (d 2) (d 3) (d 4) (a 0) (a 1) (a 2) (a 3) (a 0) := by
    simp only [stdCycle5, hdiag, heq]
  rw [hM,hY] at hc
  have hf : 0 < F 0 := by
    have hnn : 0 ≤ F 0 := mul_nonneg (mul_pos (ha _) (ha _)).le (hy.2 _ _)
    apply lt_of_le_of_ne hnn
    intro h
    have eq := congrArg (fun T : Mat => T 2 4) hc
    simp [cycle5, chordCycle5, Matrix.mul_apply, Fin.sum_univ_succ, ← h, (ha 0).ne'] at eq
    exact absurd eq (by simp [(ha 1).ne', hq.ne'])
  obtain ⟨hb,h1,h2⟩ := q1_chord_elimination _ _ _ _ _ _ _ _ _ _ (ha 0) (ha 1) (ha 2)
    (ha 3) hq hf hc
  exact reflect_of_parameters d a hd ha h1 h2 heq hb

/-- Section 5.2. The unique positive certificate diagonal can occur at any vertex. -/
theorem cycle5_q1_reflect {d a : Spec5} {Y : Mat} (hd : ∀ i, 0 ≤ d i)
    (ha : ∀ i, 0 < a i) (hy : IsSymmNonneg5 Y)
    (hc : stdCycle5 d a * Y = Y * stdCycle5 d a)
    (hp : ∀ i j, stdCycle5 d a i j * Y i j = 0)
    (hq : ∃! i, 0 < Y i i) : IsReflectCycle5 (stdCycle5 d a) := by
  obtain ⟨k,hk,hu⟩ := hq
  let σ := rotation5 k
  let T := Y.submatrix σ σ
  have hM := stdCycle5_rotate d a k
  apply IsReflectCycle5.of_submatrix (σ := σ)
  rw [hM]
  apply cycle5_q1_origin (Y := T) (d := d ∘ σ) (a := a ∘ σ) (fun i => hd _) (fun i => ha _)
    ⟨hy.1.submatrix _, fun i j => hy.2 _ _⟩
  · rw [← hM]
    exact fun i j => hp _ _
  · rw [← hM]
    change (stdCycle5 d a).submatrix σ σ * Y.submatrix σ σ =
      Y.submatrix σ σ * (stdCycle5 d a).submatrix σ σ
    rw [submatrix_mul_equiv, submatrix_mul_equiv, hc]
  · simpa [T, σ, rotation5] using hk
  · intro i hi
    apply le_antisymm _ (hy.2 _ _)
    apply le_of_not_gt
    intro h
    have he := hu (σ i) h
    exact hi (σ.injective (he.trans (by simp [σ, rotation5])))

/-! ## 5.3. Two nonadjacent positive certificate diagonals -/

namespace Q2Nonadjacent

private theorem kernel_injective {p q r a b c d e : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    {T : Mat} (ht : T.IsSymm) (hz : ∀ i j, matrix p q r a b c d e i j ≠ 0 → T i j = 0)
    (hm : matrix p q r a b c d e * T = T * matrix p q r a b c d e) (h34 : T 3 4 = 0) :
    T = 0 := by
  have shape : T = certificate (T 0 0) (T 2 2) (T 0 1) (T 1 2) (T 2 3) 0 (T 0 4) := by
    ext i j
    fin_cases i <;> fin_cases j <;> first
      | rfl | exact h34 | exact (ht.apply 3 4).trans h34 | exact ht.apply _ _
      | exact hz _ _ (by first | exact ha.ne' | exact hb.ne' | exact hc.ne' | exact hd.ne'
                               | exact he.ne' | exact hp.ne' | exact hq.ne' | exact hr.ne')
  rw [shape] at hm
  have entry (i j : Fin 5) := congrArg (fun N : Mat => N i j) hm
  have h14 := entry 1 4
  have h13 := entry 1 3
  have h24 := entry 2 4
  have h03 := entry 0 3
  have h04 := entry 0 4
  have h23 := entry 2 3
  have hxy := entry 3 4
  have h02 := entry 0 2
  have h12 := entry 1 2
  have h01 := entry 0 1
  simp [matrix,certificate,Matrix.mul_apply,Fin.sum_univ_succ] at h14 h13 h24 h03 h04 h23 hxy h02 h12 h01
  have hf : T 0 1 = 0 := by grind
  have hg : T 1 2 = 0 := by grind
  have hh : T 2 3 = 0 := by grind
  have hj : T 0 4 = 0 := by grind
  have h0 : T 0 0 = 0 := by grind
  have h2 : T 2 2 = 0 := by grind
  rw [shape,h0,h2,hf,hg,hh,hj]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Evaluation at the certificate edge (3,4) determines every entry of
the adjoint kernel on the non-reflection chart. -/
theorem kernel {p q r a b c d e : ℝ} {Y : Mat} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hy : Y.IsSymm) (hi : 0 < Y 3 4) (hcY : matrix p q r a b c d e * Y = Y * matrix p q r a b c d e)
    (hcomp : ∀ i j, matrix p q r a b c d e i j * Y i j = 0)
    (T : Mat) (ht : T.IsSymm) (hz : ∀ i j, matrix p q r a b c d e i j ≠ 0 → T i j = 0)
    (hann : ∀ L, IsSkew5 L →
      (T * (matrix p q r a b c d e * L - L * matrix p q r a b c d e)).trace = 0) :
    ∃ c : ℝ, T = c • Y := by
  let M := matrix p q r a b c d e
  have hs : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hT := commuting_of_annihilates hs ht hann
  let C := T 3 4/Y 3 4
  refine ⟨C,sub_eq_zero.mp (kernel_injective hp hq hr ha hb hc hd he (ht.sub (hy.smul C)) ?_ ?_ ?_)⟩
  · intro i j h
    simp [hz i j h,(mul_eq_zero.mp (hcomp i j)).resolve_left h]
  · change M*(T-C • Y) = (T-C • Y)*M
    rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,hT,show M*Y=Y*M from hcY]
  · simp [C,hi.ne']

/-- The four entries in the tangent direction vanish after projection. -/
theorem direction_tangent {p q r a b c d e κ ℓ ν : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (h12 : a*κ=e) (h40 : d*κ+r*ℓ=0) (h34 : b*ℓ+c+d*ν=0) (h01 : p*κ+b*ν+d*ℓ=0) :
    IsSkew5 (direction κ ℓ ν) ∧ zeroProj (matrix p q r a b c d e)
      (commutator (matrix p q r a b c d e) (direction κ ℓ ν)) = 0 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [direction]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [zeroProj_apply,commutator,matrix,direction,
        hp.ne',hq.ne',hr.ne',ha.ne',hb.ne',hc.ne',hd.ne',he.ne'] <;>
      linarith only [h12,h40,h34,h01]


theorem positive_normalized_chart {x u n p Xc A B Δ db da D m q r f g h i j W a b c d e Q₀ Q₂ : ℝ}
    (hx : 0 < x) (hu : 0 < u) (hn : 0 < n) (hn1 : n < 1)
    (hp : p=x+u) (hX : Xc=x+1) (hA : A=p+1) (hB : B=p+Xc) (hΔ : Δ=A*B+Xc)
    (hdb : db=B*u/Δ) (hda : da=x+db) (hD : D=B+db) (hm : m=(x+n*db)/da)
    (hq : q=n*db) (hr : r=x+q)
    (hf : f=Real.sqrt A) (hg : g=Real.sqrt B) (hh : h=1/Real.sqrt n)
    (hi : i=Real.sqrt D) (hj : j=Real.sqrt (Xc/m)) (hW : W=f*g*h*i*j)
    (ha : a=Real.sqrt (A*B)) (hb : b=Real.sqrt (m*Xc*D)) (hc : c=Real.sqrt (n*B))
    (hd : d=Real.sqrt (m*Xc*A)) (he : e=Real.sqrt (n*D))
    (hQ₀ : Q₀=W*(1-n)/(D*Xc)) (hQ₂ : Q₂=W*(1-m)/D)
    (hpos : 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e)
    (hcert : IsSymmNonneg5 (certificate Q₀ Q₂ f g h i j)) (hip : 0 < i)
    (hcomm : matrix p q r a b c d e * certificate Q₀ Q₂ f g h i j =
      certificate Q₀ Q₂ f g h i j * matrix p q r a b c d e) :
    HasPositiveConjugate (matrix p q r a b c d e) := by
  let M := matrix p q r a b c d e
  let Y := certificate Q₀ Q₂ f g h i j
  let κ := e/a
  let ℓ := -d*κ/r
  let ν := b*κ/r-c/d
  let K := direction κ ℓ ν
  have hand : a*κ=e ∧ d*κ+r*ℓ=0 ∧ b*ℓ+c+d*ν=0 ∧ p*κ+b*ν+d*ℓ=0 ∧
      ((M*K-K*M)*(Y*K-K*Y)).trace < 0 := by
    subst_vars
    have h₁ := q2nonadj_chart_identities x u n hx hu hn hn1
    have h₂ := q2nonadj_neg_trace x u n hx hu hn hn1
    exact ⟨h₁.1,h₁.2.1,h₁.2.2.1,h₁.2.2.2.1,h₂.2.2.2.2⟩
  obtain ⟨hp',hq',hr',ha',hb',hc',hd',he'⟩ := hpos
  have hproj := direction_tangent hp' hq' hr' ha' hb' hc' hd' he' hand.1 hand.2.1
    hand.2.2.1 hand.2.2.2.1
  have hM : IsSymmNonneg5 M := by
    constructor
    · ext l k; fin_cases l <;> fin_cases k <;> rfl
    · intro l k
      fin_cases l <;> fin_cases k <;> first
        | exact le_rfl | exact hp'.le | exact hq'.le | exact hr'.le | exact ha'.le
        | exact hb'.le | exact hc'.le | exact hd'.le | exact he'.le
  have hcomp (i j : Fin 5) : M i j*Y i j=0 := by
    fin_cases i <;> fin_cases j <;> simp [M,Y,matrix,certificate]
  have hne : Y ≠ 0 := fun h => hip.ne' (congrArg (fun T : Mat => T 3 4) h)
  exact second_order_positivity hM hne hcert hcomm hcomp
    (kernel hp' hq' hr' ha' hb' hc' hd' he' hcert.1 hip hcomm hcomp)
    ⟨K,hproj.1,hproj.2,hand.2.2.2.2⟩


structure Equations (p q r a b c d e Q₀ Q₂ f g h i j : ℝ) : Prop where
  at01 : a*g-d*j-f*p=0
  at02 : -Q₀*a+Q₂*a+b*h-e*j=0
  at03 : -Q₀*b+a*h-c*f=0
  at04 : b*i-d*f-j*r=0
  at12 : -a*f+c*h+g*p=0
  at13 : d*i=b*f
  at14 : c*i=e*g
  at23 : -c*g+e*i-h*q=0
  at24 : -Q₂*e+a*j-d*g=0
  at34 : b*j-e*h+i*q-i*r=0

theorem equations {p q r a b c d e Q₀ Q₂ f g h i j : ℝ}
    (hc : matrix p q r a b c d e * certificate Q₀ Q₂ f g h i j =
      certificate Q₀ Q₂ f g h i j * matrix p q r a b c d e) :
    Equations p q r a b c d e Q₀ Q₂ f g h i j := by
  have ent (l k : Fin 5) := congrArg (fun A : Mat => A l k) hc
  constructor
  · have h := ent 0 1
    simp [matrix,certificate] at h
    linear_combination h
  · have h := ent 0 2
    simp [matrix,certificate] at h
    linear_combination h
  · have h := ent 0 3
    simp [matrix,certificate] at h
    linear_combination h
  · have h := ent 0 4
    simp [matrix,certificate] at h
    linear_combination h
  · have h := ent 1 2
    simp [matrix,certificate] at h
    linear_combination h
  · have h := ent 1 3
    simp [matrix,certificate] at h
    linear_combination h
  · have h := ent 1 4
    simp [matrix,certificate] at h
    linear_combination h
  · have h := ent 2 3
    simp [matrix,certificate] at h
    linear_combination h
  · have h := ent 2 4
    simp [matrix,certificate] at h
    linear_combination h
  · have h := ent 3 4
    simp [matrix,certificate] at h
    linear_combination h

theorem certificate_edges_pos {p q r a b c d e Q₀ Q₂ f g h i j : ℝ}
    (E : Equations p q r a b c d e Q₀ Q₂ f g h i j)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hQ₀ : 0 < Q₀) (hQ₂ : 0 < Q₂) (hf : 0 ≤ f) (hg : 0 ≤ g) (hi : 0 ≤ i) :
    0 < f ∧ 0 < g ∧ 0 < h ∧ 0 < i ∧ 0 < j := by
  have hh : 0 < h := pos_of_mul_pos_right (show 0 < a*h by
    linarith only [E.at03,mul_pos hQ₀ hb,mul_nonneg hc.le hf]) ha.le
  have hj : 0 < j := pos_of_mul_pos_right (show 0 < a*j by
    linarith only [E.at24,mul_pos hQ₂ he,mul_nonneg hd.le hg]) ha.le
  have hi' : 0 < i := by
    by_contra! h
    have hz := le_antisymm h hi
    have fz : f = 0 := by simpa [hz,hb.ne'] using E.at13.symm
    have gz : g = 0 := by simpa [hz,he.ne'] using E.at14.symm
    have h := E.at01
    simp [fz,gz,hd.ne',hj.ne'] at h
  exact ⟨pos_of_mul_pos_right (E.at13 ▸ mul_pos hd hi') hb.le,
    pos_of_mul_pos_right (E.at14 ▸ mul_pos hc hi') he.le,hh,hi',hj⟩

private def nonadjOrder : Equiv.Perm (Fin 5) where
  toFun := ![0,3,1,4,2]
  invFun := ![0,2,4,1,3]
  left_inv := by decide
  right_inv := by decide

theorem normalized_cases {p q r a b c d e Q₀ Q₂ f g h i j : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (_hr : 0 ≤ r) (ht : 0 < p+q+r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hQ₀ : 0 < Q₀) (hQ₂ : 0 < Q₂) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hi : 0 < i) (hj : 0 < j) (hFG : a = f*g) (hZ : c*h = g) (horder : f ≤ d*j)
    (hcomm : matrix p q r a b c d e * certificate Q₀ Q₂ f g h i j =
      certificate Q₀ Q₂ f g h i j * matrix p q r a b c d e) :
    IsReflectCycle5 (matrix p q r a b c d e) ∨ HasPositiveConjugate (matrix p q r a b c d e) := by
  have E := equations hcomm
  let m := d/(j*f)
  let n := c/(g*h)
  let A := f^2
  let B := g^2
  let Xc := m*j^2
  let D := i^2
  let W := f*g*h*i*j
  have hm : 0 < m := div_pos hd (mul_pos hj hf)
  have hn : 0 < n := div_pos hc (mul_pos hg hh)
  have hA : 0 < A := sq_pos_of_pos hf
  have hB : 0 < B := sq_pos_of_pos hg
  have hX : 0 < Xc := mul_pos hm (sq_pos_of_pos hj)
  have hD : 0 < D := sq_pos_of_pos hi
  have hW : 0 < W := by dsimp [W]; positivity
  have deq : d = m*j*f := by dsimp [m]; field_simp
  have ceq : c = n*g*h := by dsimp [n]; field_simp
  have beq : b = m*j*i := by apply mul_right_cancel₀ hf.ne'; rw [← E.at13,deq]; ring
  have eeq : e = n*h*i := by apply mul_right_cancel₀ hg.ne'; rw [← E.at14,ceq]; ring
  have nh : n*h^2 = 1 := by apply mul_right_cancel₀ hg.ne'; rw [ceq] at hZ; linear_combination hZ
  have hAeq : A=p+1 := by
    have H := E.at12
    rw [hFG,hZ] at H
    apply mul_left_cancel₀ hg.ne'
    dsimp [A]; linear_combination -H
  have hBeq : B=p+Xc := by
    have H := E.at01
    rw [hFG,deq] at H
    apply mul_left_cancel₀ hf.ne'
    dsimp [B,Xc]; linear_combination H
  have hX1 : 1 ≤ Xc := by
    apply (mul_le_mul_iff_left₀ hf).mp
    rw [deq] at horder
    dsimp [Xc]; linarith only [horder]
  have qeq : q=n*(D-B) := by
    apply mul_left_cancel₀ hh.ne'
    dsimp [D,B]
    have H := E.at23
    rw [ceq,eeq] at H
    linear_combination -H
  have req : r=m*(D-A) := by
    apply mul_left_cancel₀ hj.ne'
    dsimp [D,A]
    have H := E.at04
    rw [beq,deq] at H
    linear_combination -H
  have rX : r=Xc-1+q := by
    apply mul_left_cancel₀ hi.ne'
    have H := E.at34
    rw [beq,eeq] at H
    dsimp [Xc]; linear_combination -H-i*nh
  have Q0eq : Q₀=W*(1-n)/(D*Xc) := by
    apply (eq_div_iff (mul_ne_zero hD.ne' hX.ne')).2
    have H := E.at03
    rw [hFG,beq,ceq] at H
    dsimp [W,D,Xc]; linear_combination -(i*j)*H
  have Q2eq : Q₂=W*(1-m)/D := by
    apply (eq_div_iff hD.ne').2
    have H := E.at24
    rw [hFG,eeq,deq] at H
    dsimp [W,D]; linear_combination -(h*i)*H - Q₂*i^2*nh
  have mn (t V : ℝ) (hv : 0 < V) (hpos : 0 < W*(1-t)/V) : t < 1 :=
    sub_pos.mp (pos_of_mul_pos_right ((div_pos_iff_of_pos_right hv).1 hpos) hW.le)
  have hm1 := mn m D hD (Q2eq ▸ hQ₂)
  have hn1 := mn n (D*Xc) (mul_pos hD hX) (Q0eq ▸ hQ₀)
  have eq1 : (1-m)*(Xc-1)=(m-n)*(D-B) := by
    linear_combination -rX + req - qeq - m*hAeq + m*hBeq
  have eq2 : A*B*((1-m)*Xc-(1-n))=(n-m)*Xc*D := by
    have H := E.at02
    rw [Q0eq,Q2eq,hFG,beq,eeq] at H
    field_simp [hD.ne',hX.ne'] at H
    dsimp only [W] at H
    dsimp only [A,B]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hh.ne' hi.ne') hj.ne')
    linear_combination H
  by_cases hmn : m=n
  · left
    have hXeq : Xc=1 := by
      rw [hmn, sub_self,zero_mul] at eq1
      exact sub_eq_zero.mp ((mul_eq_zero.mp eq1).resolve_left (sub_pos.mpr hn1).ne')
    have hfg : f=g := (sq_eq_sq₀ hf.le hg.le).mp (by change A=B; linarith only [hAeq,hBeq,hXeq])
    have hjh : j=h := (sq_eq_sq₀ hj.le hh.le).mp (mul_left_cancel₀ hn.ne' (by
      rw [← hmn] at nh ⊢; exact hXeq.trans nh.symm))
    have hbe : b=e := by rw [beq,eeq,hmn,hjh]
    have hdc : d=c := by rw [deq,ceq,hmn,hjh,hfg]; ring
    have hrq : r=q := by linarith only [rX,hXeq]
    refine ⟨0,q,p,b,c,a,nonadjOrder,le_rfl,hq,hp,hb,hc,ha,?_⟩
    ext l k
    fin_cases l <;> fin_cases k <;> first | rfl | exact hrq | exact hdc | exact hbe.symm
  · right
    let Δ := A*B+Xc
    have hΔ : 0 < Δ := add_pos (mul_pos hA hB) hX
    have hDmul : D*Δ=A*B*(B+1) := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hmn)
      dsimp [Δ]; linear_combination eq2-A*B*eq1
    have hXgt : 1 < Xc := lt_of_le_of_ne hX1 (by
      intro h
      rw [← h,sub_self,mul_zero] at eq1
      have hDB := (mul_eq_zero.mp eq1.symm).resolve_left (sub_ne_zero.mpr hmn)
      have hDB' := sub_eq_zero.mp hDB
      have hC : A=1 := by
        apply mul_left_cancel₀ hB.ne'
        dsimp [Δ] at hDmul
        rw [hDB', ← h] at hDmul
        linear_combination -hDmul
      have hp0 : p=0 := by linarith only [hAeq,hC]
      have hq0 : q=0 := by rw [qeq,hDB',sub_self,mul_zero]
      linarith only [rX,h,hq0,hp0,ht])
    have hDB : 0 < D-B := by
      have hge : 0 ≤ D-B := nonneg_of_mul_nonneg_right (qeq ▸ hq) hn
      apply lt_of_le_of_ne hge
      intro hz
      rw [← hz,mul_zero] at eq1
      exact (mul_pos (sub_pos.mpr hm1) (sub_pos.mpr hXgt)).ne' eq1
    let x := Xc-1
    let u := p-x
    have hx : 0 < x := sub_pos.mpr hXgt
    have hpx : p=x+u := by dsimp [u]; ring
    have hXx : Xc=x+1 := by dsimp [x]; ring
    have dbEq : (D-B)*Δ=B*u := by
      dsimp only [Δ] at hDmul ⊢
      dsimp [u,x]
      linear_combination hDmul+B*hAeq
    have hu : 0 < u := pos_of_mul_pos_right (dbEq ▸ mul_pos hDB hΔ) hB.le
    let db := D-B
    let da := x+db
    have hda : 0 < da := add_pos hx hDB
    have hDA : D-A=da := by dsimp [da,db,x]; linarith only [hAeq,hBeq]
    have heqm : m=(x+n*db)/da := (eq_div_iff hda.ne').2 (by rw [← hDA,← req,← qeq]; exact rX)
    have root (v t : ℝ) (hv : 0 < v) (h : v^2=t) : v=Real.sqrt t := by
      rw [← h,Real.sqrt_sq hv.le]
    have hj2 : j^2=Xc/m := (eq_div_iff hm.ne').2 (by dsimp [Xc]; ring)
    have hhinv : h=1/Real.sqrt n := by
      apply (eq_div_iff (Real.sqrt_pos.2 hn).ne').2
      apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
      rw [mul_pow, Real.sq_sqrt hn.le,one_pow,mul_comm,nh]
    have hip : 0 < p := hpx ▸ add_pos hx hu
    have hqp : 0 < q := qeq ▸ mul_pos hn hDB
    have hrp : 0 < r := rX ▸ add_pos hx hqp
    have hcert : IsSymmNonneg5 (certificate Q₀ Q₂ f g h i j) := by
      constructor
      · ext l k; fin_cases l <;> fin_cases k <;> rfl
      · intro l k; fin_cases l <;> fin_cases k <;> first
          | exact le_rfl | exact hQ₀.le | exact hQ₂.le | exact hf.le | exact hg.le
          | exact hh.le | exact hi.le | exact hj.le
    apply positive_normalized_chart hx hu hn hn1 hpx hXx hAeq hBeq (rfl : Δ=A*B+Xc)
      ((eq_div_iff hΔ.ne').2 dbEq) (rfl : da=x+db) (show D=B+db by dsimp [db]; ring) heqm
      qeq rX (root f A hf rfl) (root g B hg rfl) hhinv (root i D hi rfl) (root j _ hj hj2)
      (rfl : W=f*g*h*i*j)
      (root a _ ha (by rw [hFG,mul_pow])) (root b _ hb ?_) (root c _ hc ?_)
      (root d _ hd ?_) (root e _ he ?_) Q0eq Q2eq ⟨hip,hqp,hrp,ha,hb,hc,hd,he⟩ hcert hi hcomm
    · rw [beq]; dsimp [Xc,D]; ring
    · rw [ceq]; dsimp [B]; linear_combination n*g^2*nh
    · rw [deq]; dsimp [Xc,A]; ring
    · rw [eeq]; dsimp [D]; linear_combination n*i^2*nh

end Q2Nonadjacent

theorem HasPositiveConjugate.of_smul {M : Mat} {s : ℝ} (hs : 0 < s)
    (hp : HasPositiveConjugate (s • M)) : HasPositiveConjugate M := by
  obtain ⟨Q,hQ,h⟩ := hp
  refine ⟨Q,hQ,fun i j => ?_⟩
  have h' := h i j
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul] at h'
  exact pos_of_mul_pos_right h' hs.le

theorem IsReflectCycle5.of_smul {M : Mat} {s : ℝ} (hs : 0 < s)
    (hp : IsReflectCycle5 (s • M)) : IsReflectCycle5 M := by
  obtain ⟨g,e,h,x,y,z,σ,hg,he,hh,hx,hy,hz,hM⟩ := hp
  refine ⟨g/s,e/s,h/s,x/s,y/s,z/s,σ,div_nonneg hg hs.le,div_nonneg he hs.le,
    div_nonneg hh hs.le,div_pos hx hs,div_pos hy hs,div_pos hz hs,?_⟩
  ext i j
  have eq := congrArg (fun A : Mat => A i j) hM
  change s*M (σ i) (σ j) = _ at eq
  fin_cases i <;> fin_cases j <;> simp [reflect5,cycle5] at eq ⊢ <;>
    first | exact (eq_div_iff hs.ne').2 ((mul_comm ..).trans eq)
          | exact eq.resolve_left hs.ne'

namespace Q2Nonadjacent

private theorem smul_matrix (s p q r a b c d e : ℝ) :
    s • matrix p q r a b c d e = matrix (s*p) (s*q) (s*r) (s*a) (s*b) (s*c) (s*d) (s*e) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix]

private theorem smul_certificate (s Q₀ Q₂ f g h i j : ℝ) :
    s • certificate Q₀ Q₂ f g h i j = certificate (s*Q₀) (s*Q₂) (s*f) (s*g) (s*h) (s*i) (s*j) := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [certificate]

private theorem oriented_cases {p q r a b c d e Q₀ Q₂ f g h i j : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 < p+q+r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hQ₀ : 0 < Q₀) (hQ₂ : 0 < Q₂) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hi : 0 < i) (hj : 0 < j) (ho : c*h*f ≤ d*j*g)
    (hcomm : matrix p q r a b c d e * certificate Q₀ Q₂ f g h i j =
      certificate Q₀ Q₂ f g h i j * matrix p q r a b c d e) :
    IsReflectCycle5 (matrix p q r a b c d e) ∨ HasPositiveConjugate (matrix p q r a b c d e) := by
  let s := g/(c*h)
  let t := Real.sqrt (s*a/(f*g))
  have hs : 0 < s := div_pos hg (mul_pos hc hh)
  have ht' : 0 < t := Real.sqrt_pos.2 (div_pos (mul_pos hs ha) (mul_pos hf hg))
  have tt : t^2*(f*g)=s*a := (eq_div_iff (mul_ne_zero hf.ne' hg.ne')).1
    (Real.sq_sqrt (div_pos (mul_pos hs ha) (mul_pos hf hg)).le)
  have ss : s*(c*h)=g := div_mul_cancel₀ _ (mul_ne_zero hc.ne' hh.ne')
  have H := normalized_cases (mul_nonneg hs.le hp) (mul_nonneg hs.le hq) (mul_nonneg hs.le hr)
    (show 0<s*p+s*q+s*r by linarith only [mul_pos hs ht])
    (mul_pos hs ha) (mul_pos hs hb) (mul_pos hs hc) (mul_pos hs hd) (mul_pos hs he)
    (mul_pos ht' hQ₀) (mul_pos ht' hQ₂) (mul_pos ht' hf) (mul_pos ht' hg) (mul_pos ht' hh)
    (mul_pos ht' hi) (mul_pos ht' hj) (by linear_combination -tt) (by linear_combination t*ss)
    (by
      dsimp only [s]
      field_simp [hc.ne',hh.ne']
      linarith only [ho])
    (by
      rw [← smul_matrix, ← smul_certificate]
      simp only [Matrix.smul_mul,Matrix.mul_smul,hcomm,smul_smul,mul_comm s t])
  rw [← smul_matrix] at H
  exact H.imp (IsReflectCycle5.of_smul hs) (HasPositiveConjugate.of_smul hs)

private def reverseNonadj : Equiv.Perm (Fin 5) where
  toFun := ![2,1,0,4,3]
  invFun := ![2,1,0,4,3]
  left_inv := by decide
  right_inv := by decide

/-- Section 5.3 in certificate-cycle order. Vertices 0 and 2 carry the
two positive diagonal entries. -/
theorem cycle_cases {p q r a b c d e Q₀ Q₂ f g h i j : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 < p+q+r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hQ₀ : 0 < Q₀) (hQ₂ : 0 < Q₂) (hf : 0 ≤ f) (hg : 0 ≤ g) (hi : 0 ≤ i)
    (hcomm : matrix p q r a b c d e * certificate Q₀ Q₂ f g h i j =
      certificate Q₀ Q₂ f g h i j * matrix p q r a b c d e) :
    IsReflectCycle5 (matrix p q r a b c d e) ∨ HasPositiveConjugate (matrix p q r a b c d e) := by
  obtain ⟨hf',hg',hh,hi',hj⟩ := certificate_edges_pos (equations hcomm) ha hb hc hd he hQ₀ hQ₂ hf hg hi
  rcases le_total (c*h*f) (d*j*g) with ho | ho
  · exact oriented_cases hp hq hr ht ha hb hc hd he hQ₀ hQ₂ hf' hg' hh hi' hj ho hcomm
  · let σ := reverseNonadj
    have hM : (matrix p q r a b c d e).submatrix σ σ = matrix p r q a e d c b := by
      ext l k; fin_cases l <;> fin_cases k <;> rfl
    have hY : (certificate Q₀ Q₂ f g h i j).submatrix σ σ = certificate Q₂ Q₀ g f j i h := by
      ext l k; fin_cases l <;> fin_cases k <;> rfl
    have H := oriented_cases hp hr hq (by linarith only [ht]) ha he hd hc hb hQ₂ hQ₀
      hg' hf' hj hi' hh ho (by rw [← hM,← hY,submatrix_mul_equiv,submatrix_mul_equiv,hcomm])
    rw [← hM] at H
    exact H.imp IsReflectCycle5.of_submatrix (HasPositiveConjugate.of_submatrix σ)

end Q2Nonadjacent

/-! ## 5.4. Two adjacent positive certificate diagonals -/

namespace Q2Adjacent

/-- The missing-edge chart has its middle eigenvalue at most `D`.
The three test vectors have mutually orthogonal supports. On their span,
the compression has Rayleigh quotient at most `D`. -/
theorem missingEdge_third_le {D T r s x : ℝ} {lam : Spec5}
    (hr : 0 < r) (hs : 0 < s) (hx : 0 < x) (hD : 0 ≤ D) (hxs : x^2 = r^2+s^2)
    (hspec : HasSpectrum5 (missingEdgeMatrix D T r s x) lam) (ho : IsOrdered5 lam) :
    (∃ j, lam j = D) ∧ lam 2 ≤ D := by
  have hroot := congrArg (Polynomial.eval D) (hspec.symm.trans
    (q2adj_missing_edge_charpoly D T r s x hr hs hxs))
  simp [spectrumPolynomial, Polynomial.eval_prod] at hroot
  refine ⟨?_, ?_⟩
  · obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hroot
    exact ⟨i,(sub_eq_zero.mp hi).symm⟩
  · by_contra! hlt
    apply lt_irrefl (lam 2)
    let B : Matrix (Fin 5) (Fin 3) ℝ := !![1,0,0; 0,1,0; 0,0,-s; 0,0,x; 0,0,-r]
    have hsym : (missingEdgeMatrix D T r s x).IsSymm := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    apply hspec.third_lt_of_rayleigh_lt hsym ho B
    intro v hv
    have norm : 0 < (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
      apply dotProduct_self_star_pos_iff.mpr
      intro hz
      apply hv
      have v0 := congrFun hz 0
      have v1 := congrFun hz 1
      have v2 := congrFun hz 3
      simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hx.ne'] at v0 v1 v2
      funext i
      fin_cases i <;> assumption
    have upper : (B *ᵥ v) ⬝ᵥ (missingEdgeMatrix D T r s x *ᵥ (B *ᵥ v)) ≤
        D * ((B *ᵥ v) ⬝ᵥ (B *ᵥ v)) := by
      have residual : D * ((B *ᵥ v) ⬝ᵥ (B *ᵥ v)) -
          (B *ᵥ v) ⬝ᵥ (missingEdgeMatrix D T r s x *ᵥ (B *ᵥ v)) = D*(v 0^2+v 1^2) := by
        simp [B, missingEdgeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        field_simp [hr.ne', hs.ne']
        ring
      linarith only [residual, mul_nonneg hD (add_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1)))]
    exact upper.trans_lt (mul_lt_mul_of_pos_right hlt norm)

/-- On the gamma-zero chart the rotated odd and even blocks provide a
reflection realization for the same list, including all multiplicities. -/
theorem gamma0_reflection_realization {x h w c s : ℝ} {lam : Spec5} (hh : 0 < h) (hhx : h < x)
    (hw : w^2 = x*(2*x-h)) (hu : c^2+s^2 = 1)
    (hsp : HasSpectrum5 (gamma0Matrix x h w c s) lam) :
    IsReflectCycle5 (gammaReflection x h) ∧ IsSymmNonneg5 (gammaReflection x h) ∧
      HasSpectrum5 (gammaReflection x h) lam := by
  have hx := hh.trans hhx
  have hz : 0 < x-h/2 := by linarith
  have hy : 0 < Real.sqrt (x*(2*x-h)/2) :=
    Real.sqrt_pos.2 (div_pos (mul_pos hx (by linarith)) (by norm_num))
  have hc := (q2adj_gamma0_orth x h w c s hh hhx hw hu).2.2.2
  exact ⟨⟨h/2,0,h,x,_,_,Equiv.refl _,by positivity,le_rfl,hh.le,hx,hy,hz,rfl⟩,
    ⟨reflect5_isSymm ..,reflect5_nonneg _ _ _ _ _ _ (by positivity) le_rfl hh.le hx.le hy.le hz.le⟩,
    hc.2.trans (hc.1.symm.trans hsp)⟩

/-- Recover the two-missing-edge chart directly from the unscaled commuting pair. -/
theorem missingEdge_of_commute {d x q w : Spec5} (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i)
    (h0 : d 0 = 0) (h1 : d 1 = 0) (_hq0 : 0 < q 0) (hq1 : 0 < q 1)
    (hq2 : q 2 = 0) (hq3 : q 3 = 0) (hq4 : q 4 = 0)
    (hw1 : w 1 = 0) (hw4 : w 4 = 0)
    (hc : chordCycle5 d x * stdCycle5 q w = stdCycle5 q w * chordCycle5 d x) :
    x 0 = x 1 ∧ x 0^2 = x 2^2+x 4^2 ∧
      chordCycle5 d x = missingEdgeMatrix (d 3) (x 3) (x 2) (x 4) (x 0) := by
  obtain ⟨hA,hB⟩ := cycle5_commutator_equations hc
  have e1 := hA 1
  have e2 := hA 2
  have e3 := hA 3
  have e4 := hA 4
  have c0 := hB 0
  have c1 := hB 1
  have c2 := hB 2
  have c4 := hB 4
  simp [hw1, hw4, hq2, hq3, hq4, show -(1 : Fin 5) = 4 from rfl,
    show -(2 : Fin 5) = 3 from rfl] at e1 e2 e3 e4 c0 c1 c2 c4
  have hw3 : 0 < w 3 := by
    by_contra! hn
    have hz := le_antisymm hn (hw 3)
    simp [hz, (hx 0).ne',hq1.ne'] at c0
  have hv : 0 < w 0 := by
    by_contra! hn
    have hz := le_antisymm hn (hw 0)
    simp [hz, (hx 4).ne',hw3.ne'] at e4
  have hsq0 : x 0^2 = x 2^2+x 4^2 := by
    apply mul_right_cancel₀ hv.ne'
    apply mul_left_cancel₀ (hx 0).ne'
    linear_combination (x 0^2-x 2^2)*e4 + x 0*x 4*c2 + x 2*x 4*c0
  have hsq1 : x 1^2 = x 2^2+x 4^2 := by
    apply mul_right_cancel₀ hv.ne'
    apply mul_left_cancel₀ (hx 1).ne'
    linear_combination (x 4^2-x 1^2)*e1 - x 1*x 2*c4 - x 4*x 2*c1
  have he := (sq_eq_sq₀ (hx 0).le (hx 1).le).mp (hsq0.trans hsq1.symm)
  have hw2' : w 2 = x 0*w 0/x 2 := by
    apply (eq_div_iff (hx _).ne').2
    rw [he]
    linear_combination e1
  have hw3' : w 3 = x 0*w 0/x 4 := by
    apply (eq_div_iff (hx _).ne').2
    linear_combination -e4
  rw [hw2',hw3'] at e2 e3
  field_simp [(hx _).ne', hv.ne'] at e2 e3
  simp [(hx 0).ne',hv.ne'] at e2 e3
  have hd2 : d 2 = d 3 - x 3*x 2/x 4 := by
    field_simp [(hx _).ne']
    linarith only [e2]
  have hd4 : d 4 = d 3 - x 3*x 4/x 2 := by
    field_simp [(hx _).ne']
    linarith only [e3]
  refine ⟨he,hsq0,?_⟩
  simp only [chordCycle5, missingEdgeMatrix, h0, h1, hd2, hd4, he]


private def reflectOrder : Equiv.Perm (Fin 5) where
  toFun := ![2,0,3,1,4]
  invFun := ![1,3,0,2,4]
  left_inv := by decide
  right_inv := by decide

theorem reflection_of_equal_parameters {d x : Spec5} (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 < x i)
    (h0 : d 0 = d 1) (h2 : d 2 = d 4) (h01 : x 0 = x 1) (h24 : x 2 = x 4) :
    IsReflectCycle5 (chordCycle5 d x) := by
  refine ⟨d 2,d 0,d 3,x 0,x 2,x 3,reflectOrder,hd _,hd _,hd _,hx _,hx _,hx _,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> first
    | rfl | exact h0.symm | exact h2.symm | exact h01.symm | exact h24.symm

private theorem missing_single_scalar {a r s T t u v Q₀ Q₁ d D e : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) (hT : 0 < T) (ht : 0 < t)
    (hQ₀ : 0 < Q₀) (hQ₁ : 0 < Q₁)
    (q0 : a*Q₁ + T*t - r*v = 0) (q1 : -a*Q₀+s*u-T*t = 0)
    (q2 : -r*Q₁+a*v = 0) (q4 : s*Q₀-a*u = 0)
    (c1 : -d*t+r*u = 0) (c2 : (d-D)*u+T*v-r*t = 0)
    (c3 : (D-e)*v+s*t-T*u = 0) (c4 : e*t-s*v = 0) : r = s ∧ d = e := by
  have hrQ : (r^2-a^2)*Q₁ = a*T*t := by linear_combination -a*q0-r*q2
  have hsQ : (s^2-a^2)*Q₀ = a*T*t := by linear_combination a*q1+s*q4
  have hR : 0 < r^2-a^2 := pos_of_mul_pos_left (hrQ ▸ (show 0 < a*T*t by positivity)) hQ₁.le
  have hS : 0 < s^2-a^2 := pos_of_mul_pos_left (hsQ ▸ (show 0 < a*T*t by positivity)) hQ₀.le
  have hu : u = s*T*t/(s^2-a^2) := by
    apply (eq_div_iff hS.ne').2
    apply mul_left_cancel₀ ha.ne'
    linear_combination s*hsQ-(s^2-a^2)*q4
  have hv : v = r*T*t/(r^2-a^2) := by
    apply (eq_div_iff hR.ne').2
    apply mul_left_cancel₀ ha.ne'
    linear_combination r*hrQ+(r^2-a^2)*q2
  have hd : d = r*s*T/(s^2-a^2) := by
    apply (eq_div_iff hS.ne').2
    apply mul_right_cancel₀ ht.ne'
    rw [hu] at c1
    field_simp [hS.ne'] at c1
    linear_combination -c1
  have he : e = s*r*T/(r^2-a^2) := by
    apply (eq_div_iff hR.ne').2
    apply mul_right_cancel₀ ht.ne'
    rw [hv] at c4
    field_simp [hR.ne'] at c4
    linear_combination c4
  have hu' : 0 < u := hu ▸ div_pos (by positivity) hS
  have hv' : 0 < v := hv ▸ div_pos (by positivity) hR
  have path : d+(T*v-r*t)/u = e+(T*u-s*t)/v := by
    field_simp [hu'.ne',hv'.ne']
    linear_combination v*c2+u*c3
  have diff : d+(T*v-r*t)/u - (e+(T*u-s*t)/v) =
      a^2*(r^2-s^2)*(T^2*a^2+(r^2-a^2)*(s^2-a^2))/(T*r*s*(r^2-a^2)*(s^2-a^2)) := by
    rw [hd,he,hu,hv]
    field_simp [hR.ne',hS.ne',hT.ne',ht.ne',hr.ne',hs.ne']
    ring
  rw [path, sub_self] at diff
  have num := (div_eq_zero_iff.mp diff.symm).resolve_right (by positivity)
  have hsq : r^2 = s^2 := sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp num).resolve_right (by positivity))).resolve_left (by positivity))
  have hrs := (sq_eq_sq₀ hr.le hs.le).mp hsq
  exact ⟨hrs, by rw [hd,he,hrs]⟩

/-- The single missing certificate edge between the two positive diagonals. -/
theorem missing_single_reflect {d x q w : Spec5} (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 < x i)
    (h0 : d 0 = 0) (h1 : d 1 = 0) (hQ₀ : 0 < q 0) (hQ₁ : 0 < q 1)
    (hq2 : q 2 = 0) (hq3 : q 3 = 0) (hq4 : q 4 = 0) (hw0 : w 0 = 0) (ht : 0 < w 1)
    (hc : chordCycle5 d x * stdCycle5 q w = stdCycle5 q w * chordCycle5 d x) :
    IsReflectCycle5 (chordCycle5 d x) := by
  obtain ⟨ha,hb⟩ := cycle5_commutator_equations hc
  have a0 := ha 0
  have b3 := hb 3
  simp [h0,h1,hq2,hq4,show -(1 : Fin 5) = 4 from rfl] at a0 b3
  have heq : x 0 = x 1 := by
    apply (sq_eq_sq₀ (hx 0).le (hx 1).le).mp
    apply mul_right_cancel₀ ht.ne'
    linear_combination -x 1*a0-x 0*b3
  have hwt : w 4 = w 1 := by
    rw [heq] at a0
    apply mul_left_cancel₀ (hx 1).ne'
    linear_combination -a0
  have a1 := ha 1
  have a2 := ha 2
  have a3 := ha 3
  have a4 := ha 4
  have b0 := hb 0
  have b1 := hb 1
  have b2 := hb 2
  have b4 := hb 4
  simp [h0,h1,hw0,hq2,hq3,hq4,hwt,heq,show -(1 : Fin 5) = 4 from rfl,
    show -(2 : Fin 5) = 3 from rfl] at a1 a2 a3 a4 b0 b1 b2 b4
  obtain ⟨hrs,hde⟩ := missing_single_scalar (a := x 1) (r := x 2) (s := x 4)
    (T := x 3) (t := w 1) (u := w 2) (v := w 3) (Q₀ := q 0) (Q₁ := q 1)
    (d := d 2) (D := d 3) (e := d 4) (hx _) (hx _) (hx _) (hx _) ht hQ₀ hQ₁
    (by linarith only [b0]) (by linarith only [b1]) (by linarith only [b2])
    (by linarith only [b4]) (by linarith only [a1]) (by linarith only [a2])
    (by linarith only [a3]) (by linarith only [a4])
  exact reflection_of_equal_parameters hd hx (h0.trans h1.symm) hde heq hrs


def blockCycle (x d e w u v h : ℝ) : Mat :=
  !![0,0,x,0,u; 0,0,0,x,v; x,0,d,w,0; 0,x,w,e,0; u,v,0,0,h]

def blockCert (p t q x a b : ℝ) : Mat :=
  !![p,t,0,x,0; t,q,x,0,0; 0,x,0,0,a; x,0,0,0,b; 0,0,a,b,0]

private def J0 : Mat := !![0,1,0,0,0; -1,0,0,0,0; 0,0,0,1,0; 0,0,-1,0,0; 0,0,0,0,0]
private def J1 (α f g : ℝ) : Mat :=
  !![0,α,0,1,0; -α,0,-1,0,0; 0,1,0,0,f; -1,0,0,0,g; 0,0,-f,-g,0]

private def H (M K : Mat) := M*K-K*M
private def pairing (M Y K L : Mat) := ((H M K)*(H Y L)).trace

private theorem block_injective {x d e w u v : ℝ} (hx : 0 < x) (hd : 0 < d) (he : 0 < e)
    (hw : 0 < w) (hu : 0 < u) (hv : 0 < v) (hΔ : d*e-w^2 ≠ 0)
    {T : Mat} (hs : T.IsSymm) (hz : ∀ i j, blockCycle x d e w u v (d+e) i j ≠ 0 → T i j = 0)
    (hc : blockCycle x d e w u v (d+e)*T = T*blockCycle x d e w u v (d+e)) (h03 : T 0 3=0) :
    T=0 := by
  have shape : T = !![T 0 0,T 0 1,0,0,0; T 0 1,T 1 1,T 1 2,0,0; 0,T 1 2,0,0,T 2 4;
      0,0,0,0,T 3 4; 0,0,T 2 4,T 3 4,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> first
      | rfl | exact h03 | exact (hs.apply 0 3).trans h03
      | exact hs.apply _ _
      | exact hz _ _ (by first | exact hx.ne' | exact hd.ne' | exact he.ne' | exact hw.ne'
                               | exact hu.ne' | exact hv.ne' | exact (add_pos hd he).ne')
  rw [shape] at hc
  have entry (i j : Fin 5) := congrArg (fun N : Mat => N i j) hc
  have e01 := entry 0 1
  have e02 := entry 0 2
  have e03 := entry 0 3
  have e13 := entry 1 3
  have e24 := entry 2 4
  have e34 := entry 3 4
  simp [blockCycle] at e01 e02 e03 e13 e24 e34
  have hz12 : T 1 2=0 := by grind
  have ha : T 2 4=0 := by
    apply mul_left_cancel₀ hΔ
    simp only [hz12,zero_mul,zero_add] at e24
    linear_combination -d*e24-w*e34
  have hb : T 3 4=0 := by grind
  have hp : T 0 0=0 := by grind
  have hq : T 1 1=0 := by grind
  have ht : T 0 1=0 := by grind
  rw [shape,ha,hb,hp,hq,ht,hz12]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem pairing_sub (M Y K L : Mat) (s : ℝ) :
    pairing M Y (K-s • L) (K-s • L) = pairing M Y K K -
      s*(pairing M Y L K+pairing M Y K L)+s^2*pairing M Y L L := by
  have eq (A : Mat) : H A (K-s • L) = H A K - s • H A L := by
    simp only [H,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
    abel
  simp only [pairing,eq,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul]
  ring

set_option maxHeartbeats 1800000 in
private theorem block_pairings (x d e w u v κ : ℝ) (hx : 0 < x) (hΔ : d*e-w^2 ≠ 0)
    (hu : u^2=κ*d-(d*e-w^2)) (hv : v^2=κ*e-(d*e-w^2)) :
    let Δ := d*e-w^2
    let a := -x*(d*v+w*u)/Δ
    let b := -x*(w*v+e*u)/Δ
    let Y := blockCert (u*a/x-w) (u*b/x-e) (v*b/x-w) x a b
    let M := blockCycle x d e w u v (d+e)
    let f := (w*u-d*v)/Δ
    let g := (e*u-w*v)/Δ
    let L := J1 (-(e+u*g)/x) f g
    let c := 4*x*(d+e)*(κ*w-u*v)/Δ
    pairing M Y J0 J0=0 ∧ pairing M Y J0 L=c ∧ pairing M Y L J0=c := by
  dsimp only
  have cross : ∀ a b : ℝ, a=b+4*w*x*((u^2-(κ*d-(d*e-w^2)))+
      (v^2-(κ*e-(d*e-w^2))))/(d*e-w^2) → a=b := by simp [hu,hv]
  constructor
  · simp [pairing,H,blockCycle,blockCert,J0,Matrix.trace,Fin.sum_univ_succ]
  · constructor <;> apply cross <;>
      generalize hD : d*e-w^2=Δ at hΔ ⊢ <;>
      simp [pairing,H,blockCycle,blockCert,J0,J1,Matrix.trace,Fin.sum_univ_succ] <;>
      field_simp [hx.ne',hΔ] <;> rw [← hD] <;> ring

set_option maxHeartbeats 2000000 in
private theorem block_tangents (x d e w u v κ : ℝ) (hx : 0 < x) (hd : 0 < d) (he : 0 < e)
    (hw : 0 < w) (hu : 0 < u) (hv : 0 < v) (hΔ : d*e-w^2 ≠ 0)
    (hus : u^2=κ*d-(d*e-w^2)) (hvs : v^2=κ*e-(d*e-w^2)) :
    let Δ := d*e-w^2
    let M := blockCycle x d e w u v (d+e)
    let f := (w*u-d*v)/Δ
    let g := (e*u-w*v)/Δ
    let L := J1 (-(e+u*g)/x) f g
    zeroProj M (H M J0)=0 ∧ zeroProj M (H M L)=0 := by
  dsimp only
  have ident : e*u^2-d*v^2 = (d-e)*(d*e-w^2) := by linear_combination e*hus-d*hvs
  generalize hD : d*e-w^2 = Δ at hΔ ⊢
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [zeroProj_apply,blockCycle,J0,J1,H,hx.ne',hd.ne',he.ne',hw.ne',hu.ne',hv.ne',
      (add_pos hd he).ne'] <;> field_simp [hx.ne',hΔ] <;> rw [← hD] <;>
    first | (ring; done) | linear_combination ident | linear_combination -ident

/-- If the mixed trace coefficient is nonzero, a linear combination of the
two tangent matrices has negative trace. -/
theorem block_positive {x d e w u v κ p t q a b : ℝ}
    (hx : 0 < x) (hd : 0 < d) (he : 0 < e) (hw : 0 < w) (hu : 0 < u) (hv : 0 < v)
    (hΔ : d*e-w^2 ≠ 0) (hus : u^2=κ*d-(d*e-w^2)) (hvs : v^2=κ*e-(d*e-w^2))
    (hγ : κ*w ≠ u*v) (ha : a= -x*(d*v+w*u)/(d*e-w^2)) (hb : b= -x*(w*v+e*u)/(d*e-w^2))
    (hp : p=u*a/x-w) (ht : t=u*b/x-e) (hq : q=v*b/x-w)
    (hy : IsSymmNonneg5 (blockCert p t q x a b))
    (hc : blockCycle x d e w u v (d+e)*blockCert p t q x a b =
      blockCert p t q x a b*blockCycle x d e w u v (d+e)) : HasPositiveConjugate (blockCycle x d e w u v (d+e)) := by
  let M := blockCycle x d e w u v (d+e)
  let Y := blockCert p t q x a b
  let Δ := d*e-w^2
  let f := (w*u-d*v)/Δ
  let g := (e*u-w*v)/Δ
  let L := J1 (-(e+u*g)/x) f g
  let c := 4*x*(d+e)*(κ*w-u*v)/Δ
  have hC : c ≠ 0 := div_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr hγ)) hΔ
  have hpair : pairing M Y J0 J0=0 ∧ pairing M Y J0 L=c ∧ pairing M Y L J0=c := by
    subst p t q a b
    exact block_pairings x d e w u v κ hx hΔ hus hvs
  have hproj := block_tangents x d e w u v κ hx hd he hw hu hv hΔ hus hvs
  have hM : IsSymmNonneg5 M := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i j
      fin_cases i <;> fin_cases j <;> first
        | exact le_rfl | exact hx.le | exact hd.le
        | exact he.le | exact hu.le | exact hv.le | exact hw.le | exact (add_pos hd he).le
  have hcomp (i j : Fin 5) : M i j*Y i j=0 := by
    fin_cases i <;> fin_cases j <;> simp [M,Y,blockCycle,blockCert]
  apply second_order_positivity hM (fun h => hx.ne' (congrArg (fun A : Mat => A 0 3) h))
    hy hc hcomp
  · intro T hT hz hann
    have hcT := commuting_of_annihilates hM.1 hT hann
    let C := T 0 3/x
    refine ⟨C,sub_eq_zero.mp (block_injective hx hd he hw hu hv hΔ (hT.sub (hy.1.smul C)) ?_ ?_ ?_)⟩
    · intro i j h
      change T i j-C*Y i j = 0
      simp [hz i j h,(mul_eq_zero.mp (hcomp i j)).resolve_left h]
    · change M*(T-C • Y)=(T-C • Y)*M
      rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,hcT,show M*Y=Y*M from hc]
    · change T 0 3 - (T 0 3/x)*x=0
      simp [hx.ne']
  · let s := (pairing M Y L L+1)/(2*c)
    refine ⟨L-s • J0,?_,?_,?_⟩
    · have h0 : J0ᵀ = -J0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [J0]
      have h1 : Lᵀ = -L := by ext i j; fin_cases i <;> fin_cases j <;> simp [L,J1]
      change (L-s • J0)ᵀ = -(L-s • J0)
      rw [transpose_sub,transpose_smul,h0,h1,smul_neg]
      abel
    · have E : H M (L-s • J0) = H M L - s • H M J0 := by
        simp only [H,mul_sub,sub_mul,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
        abel
      change zeroProj M (H M (L-s • J0))=0
      rw [E,map_sub,map_smul,show zeroProj M (H M L)=0 from hproj.2,
        show zeroProj M (H M J0)=0 from hproj.1,smul_zero,sub_zero]
    · change pairing M Y (L-s • J0) (L-s • J0)<0
      rw [pairing_sub,hpair.1,hpair.2.1,hpair.2.2,mul_zero,add_zero]
      have hs : s*(c+c) = pairing M Y L L+1 := by dsimp [s]; field_simp [hC]; ring
      rw [hs]
      linarith

end Q2Adjacent

def ReflectRealizes (lam : Spec5) : Prop :=
  ∃ N, IsReflectCycle5 N ∧ IsSymmNonneg5 N ∧ HasSpectrum5 N lam

theorem ReflectRealizes.of_smul {lam : Spec5} {s : ℝ} (hs : 0 < s)
    (h : ReflectRealizes (s • lam)) : ReflectRealizes lam := by
  obtain ⟨N,hr,hn,hp⟩ := h
  have eq : s • (s⁻¹ • N)=N := by simp [smul_smul,hs.ne']
  refine ⟨s⁻¹ • N,IsReflectCycle5.of_smul hs (eq.symm ▸ hr),hn.smul (inv_pos.mpr hs).le,?_⟩
  simpa [smul_smul,hs.ne'] using hp.smul hn.1 s⁻¹

namespace Q2Adjacent

private def blockReflectionOrder : Equiv.Perm (Fin 5) where
  toFun := ![2,0,4,1,3]
  invFun := ![1,3,0,4,2]
  left_inv := by decide
  right_inv := by decide

private theorem gamma_reflects {x d e w u v κ : ℝ} {lam : Spec5}
    (hx : 0 < x) (hd : 0 < d) (he : 0 < e) (hw : 0 < w) (hu : 0 < u) (hv : 0 < v)
    (hΔ : d*e-w^2<0) (hus : u^2=κ*d-(d*e-w^2)) (hvs : v^2=κ*e-(d*e-w^2))
    (hxs : x^2=κ*(d+e)-(d*e-w^2)) (hγ : κ*w=u*v)
    (hspec : HasSpectrum5 (blockCycle x d e w u v (d+e)) lam) : ReflectRealizes lam := by
  let h := d+e
  have hh : 0 < h := add_pos hd he
  let Δ := d*e-w^2
  have hκ : 0 < κ := pos_of_mul_pos_left (hγ ▸ mul_pos hu hv) hw.le
  have dh : Δ=κ*h-κ^2 := by
    apply mul_right_cancel₀ hΔ.ne
    have E : (κ*d-Δ)*(κ*e-Δ)=(κ*w)^2 := by rw [← hus,← hvs,hγ,mul_pow]
    dsimp only [Δ,h] at E ⊢
    linear_combination E
  have hkx : κ=x := (sq_eq_sq₀ hκ.le hx.le).mp (by change x^2=κ*h-Δ at hxs; linarith only [hxs,dh])
  subst κ
  have hxgt : h<x := by
    apply (mul_lt_mul_iff_right₀ hx).mp
    change 0 > Δ at hΔ
    nlinarith only [hΔ,dh]
  let W := Real.sqrt (u^2+v^2)
  have hW : 0 < W := Real.sqrt_pos.2 (add_pos (sq_pos_of_pos hu) (sq_pos_of_pos hv))
  have hW' : W^2 = u^2+v^2 := Real.sq_sqrt (by positivity)
  have hWs : W^2 = x*(2*x-h) := by
    change u^2=x*d-Δ at hus
    change v^2=x*e-Δ at hvs
    dsimp only [h] at dh ⊢
    linear_combination hW'+hus+hvs-2*dh
  have htrig : (u/W)^2+(v/W)^2=1 := by field_simp [hW.ne']; linarith only [hW']
  have hd' : h-x+(2*x-h)*(u/W)^2=d := by
    field_simp [hW.ne']
    rw [hWs]
    dsimp only [Δ,h] at dh ⊢
    linear_combination (2*x-(d+e))*(hus-dh)
  have he' : h-x+(2*x-h)*(v/W)^2=e := by
    field_simp [hW.ne']
    rw [hWs]
    dsimp only [Δ,h] at dh ⊢
    linear_combination (2*x-(d+e))*(hvs-dh)
  have hw' : (2*x-h)*(u/W)*(v/W)=w := by
    field_simp [hW.ne']
    rw [hWs]; linear_combination -(2*x-h)*hγ
  have hM : gamma0Matrix x h W (u/W) (v/W) = blockCycle x d e w u v (d+e) := by
    simp [gamma0Matrix,blockCycle,hd',he',hw',h, show W*(u/W)=u by field_simp, show W*(v/W)=v by field_simp]
  obtain ⟨hr,hn,hp⟩ := gamma0_reflection_realization hh hxgt hWs htrig (hM.symm ▸ hspec)
  exact ⟨_,hr,hn,hp⟩

private structure BlockEqs (x d e w u v h p q a b : ℝ) : Prop where
  e02 : a*u=(p+w)*x
  e03 : b*u=(e+1)*x
  e04 : a*x=p*u+v
  e12 : a*v=(d+1)*x
  e13 : b*v=(q+w)*x
  e14 : b*x=q*v+u
  e24 : a*(d-h)+b*w=v*x
  e34 : a*w+b*(e-h)=u*x

private theorem block_eqs {x d e w u v h p q a b : ℝ}
    (hc : blockCycle x d e w u v h*blockCert p 1 q x a b =
      blockCert p 1 q x a b*blockCycle x d e w u v h) : BlockEqs x d e w u v h p q a b := by
  have ent (i j : Fin 5) := congrArg (fun T : Mat => T i j) hc
  constructor
  · have E := ent 0 2; simp [blockCycle,blockCert] at E; linear_combination E
  · have E := ent 0 3; simp [blockCycle,blockCert] at E; linear_combination E
  · have E := ent 0 4; simp [blockCycle,blockCert] at E; linear_combination E
  · have E := ent 1 2; simp [blockCycle,blockCert] at E; linear_combination E
  · have E := ent 1 3; simp [blockCycle,blockCert] at E; linear_combination E
  · have E := ent 1 4; simp [blockCycle,blockCert] at E; linear_combination E
  · have E := ent 2 4; simp [blockCycle,blockCert] at E; linear_combination E
  · have E := ent 3 4; simp [blockCycle,blockCert] at E; linear_combination E

/-- Normalize the common matrix edge and the central certificate edge before
entering this chart. The chart still allows repeated eigenvalues. -/
theorem complete_normalized {x d e w u v h p q a b : ℝ} {lam : Spec5}
    (hx : 0 < x) (hw : 0 < w) (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (he : 0 ≤ e) (hh : 0 ≤ h) (htr : 0 < d+e+h)
    (hc : blockCycle x d e w u v h*blockCert p 1 q x a b =
      blockCert p 1 q x a b*blockCycle x d e w u v h)
    (hspec : HasSpectrum5 (blockCycle x d e w u v h) lam) :
    ReflectRealizes lam ∨ HasPositiveConjugate (blockCycle x d e w u v h) := by
  have E := block_eqs hc
  let m := v/(x*a)
  let n := u/(x*b)
  let l := w/(a*b)
  have hm : 0 < m := div_pos hv (mul_pos hx ha)
  have hn : 0 < n := div_pos hu (mul_pos hx hb)
  have hl : 0 < l := div_pos hw (mul_pos ha hb)
  have veq : v=m*x*a := by dsimp [m]; field_simp
  have ueq : u=n*x*b := by dsimp [n]; field_simp
  have weq : w=l*a*b := by dsimp [l]; field_simp
  have peq : p=(n-l)*a*b := by
    apply mul_right_cancel₀ hx.ne'
    have H := E.e02
    rw [ueq,weq] at H
    linear_combination -H
  have qeq : q=(m-l)*a*b := by
    apply mul_right_cancel₀ hx.ne'
    have H := E.e13
    rw [veq,weq] at H
    linear_combination -H
  have hnl : 0 < n-l := pos_of_mul_pos_left (pos_of_mul_pos_left (peq ▸ hp) hb.le) ha.le
  have hml : 0 < m-l := pos_of_mul_pos_left (pos_of_mul_pos_left (qeq ▸ hq) hb.le) ha.le
  have asq : m*(m-l)*a^2=1-n := by
    apply mul_left_cancel₀ (mul_ne_zero hx.ne' hb.ne')
    have H := E.e14
    rw [qeq,veq,ueq] at H; linear_combination -H
  have bsq : n*(n-l)*b^2=1-m := by
    apply mul_left_cancel₀ (mul_ne_zero hx.ne' ha.ne')
    have H := E.e04
    rw [peq,veq,ueq] at H; linear_combination -H
  have deq : d=m*a^2-1 := by
    apply mul_right_cancel₀ hx.ne'
    have H := E.e12
    rw [veq] at H; linear_combination -H
  have eeq : e=n*b^2-1 := by
    apply mul_right_cancel₀ hx.ne'
    have H := E.e03
    rw [ueq] at H; linear_combination -H
  have h1 : h=d+l*b^2-m*x^2 := by
    apply mul_left_cancel₀ ha.ne'
    have H := E.e24
    rw [veq,weq] at H; linear_combination -H
  have h2 : h=e+l*a^2-n*x^2 := by
    apply mul_left_cancel₀ hb.ne'
    have H := E.e34
    rw [ueq,weq] at H; linear_combination -H
  have hM : IsSymmNonneg5 (blockCycle x d e w u v h) := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i j; fin_cases i <;> fin_cases j <;> first
        | exact le_rfl | exact hx.le | exact hu.le | exact hv.le | exact hw.le
        | exact hd | exact he | exact hh
  by_cases hmn : m=n
  · left
    have hab : a=b := (sq_eq_sq₀ ha.le hb.le).mp (mul_left_cancel₀
      (mul_ne_zero hm.ne' hml.ne') (by rw [← hmn] at bsq asq; exact asq.trans bsq.symm))
    have hde : d=e := by rw [deq,eeq,hmn,hab]
    have huv : u=v := by rw [ueq,veq,hmn,hab]
    refine ⟨_,⟨d,0,h,x,u,w,blockReflectionOrder,hd,le_rfl,hh,hx,hu,hw,?_⟩,hM,hspec⟩
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact hde.symm | exact huv.symm
  · have Xeq : m*n*x^2=m+n-1 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hmn)
      linear_combination m*n*(h1-h2+deq-eeq)+n*asq-m*bsq
    have hde : h=d+e := by
      apply mul_left_cancel₀ hn.ne'
      linear_combination n*(h1-eeq)-bsq-Xeq
    have deR : d*(m-l)=l-(m+n-1) := by linear_combination (m-l)*deq+asq
    have eeR : e*(n-l)=l-(m+n-1) := by linear_combination (n-l)*eeq+bsq
    have hE : 0 < l-(m+n-1) := by
      by_contra! H
      have hz : l-(m+n-1)=0 := le_antisymm H (deR ▸ mul_nonneg hd hml.le)
      have hdz := (mul_eq_zero.mp (deR.trans hz)).resolve_right hml.ne'
      have hez := (mul_eq_zero.mp (eeR.trans hz)).resolve_right hnl.ne'
      linarith only [htr,hde,hdz,hez]
    have hdp := pos_of_mul_pos_left (deR.symm ▸ hE) hml.le
    have hep := pos_of_mul_pos_left (eeR.symm ▸ hE) hnl.le
    have hne : d ≠ e := by
      intro H
      apply hmn
      have hp' := mul_left_cancel₀ hdp.ne' (show d*(m-l)=d*(n-l) by rw [deR,H,eeR])
      linarith
    have c24 : w*b-e*a=x*v := by linear_combination E.e24+a*hde
    have c34 : w*a-d*b=x*u := by linear_combination E.e34+b*hde
    let Δ := d*e-w^2
    have hΔ : Δ < 0 := by
      have F : e*a<w*b := by linarith only [c24,mul_pos hx hv]
      have G : d*b<w*a := by linarith only [c34,mul_pos hx hu]
      have lt := mul_lt_mul_of_pos_left G (mul_pos hep ha)
      have lt' := mul_lt_mul_of_pos_right F (mul_pos hw ha)
      have I : d*e*(a*b)<w^2*(a*b) := by nlinarith only [lt,lt']
      exact sub_neg.mpr ((mul_lt_mul_iff_left₀ (mul_pos ha hb)).mp I)
    have amul : a*Δ= -x*(d*v+w*u) := by dsimp [Δ]; linear_combination -d*c24-w*c34
    have bmul : b*Δ= -x*(w*v+e*u) := by dsimp [Δ]; linear_combination -w*c24-e*c34
    have eqA : d*v^2+w*u*v= -Δ*(d+1) := by
      apply mul_left_cancel₀ hx.ne'
      linear_combination v*amul-Δ*E.e12
    have eqB : e*u^2+w*u*v= -Δ*(e+1) := by
      apply mul_left_cancel₀ hx.ne'
      linear_combination u*bmul-Δ*E.e03
    let κ := (u^2+Δ)/d
    have hus : u^2=κ*d-Δ := by dsimp [κ]; field_simp; ring
    have hvs : v^2=κ*e-Δ := by
      apply mul_left_cancel₀ hdp.ne'
      linear_combination eqA-eqB+e*hus
    have idX : (d-e)*x^2=d*u^2-e*v^2 := by
      apply mul_left_cancel₀ hx.ne'
      linear_combination x*(v*E.e04-x*E.e12-u*E.e14+x*E.e03) +
        u^2*E.e12-u*v*E.e02-v^2*E.e03+u*v*E.e13
    have hxs : x^2=κ*(d+e)-Δ := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
      linear_combination idX+d*hus-e*hvs
    have ke : κ*e=x^2-u^2 := by linear_combination hus-hxs
    have kE : κ*(l-(m+n-1))=x^2*(m*n-l) := by
      rw [← eeR,← mul_assoc,ke,ueq]
      linear_combination -(x^2*n)*bsq
    have uvw : u*v*l=w*m*n*x^2 := by rw [ueq,veq,weq]; ring
    have gamma : (κ*w-u*v)*(l*(l-(m+n-1))) =
        w*x^2*(m*n*(m+n-1)-l^2) := by
      linear_combination w*l*kE-(l-(m+n-1))*uvw
    rw [hde] at hspec hc ⊢
    by_cases hΓ : m*n*(m+n-1)-l^2=0
    · have hγ : κ*w=u*v := sub_eq_zero.mp ((mul_eq_zero.mp
        (show (κ*w-u*v)*(l*(l-(m+n-1)))=0 by rw [gamma,hΓ,mul_zero])).resolve_right
        (mul_pos hl hE).ne')
      exact Or.inl (gamma_reflects hx hdp hep hw hu hv hΔ hus hvs hxs hγ hspec)
    · right
      have hγ : κ*w≠u*v := by
        intro heq
        rw [heq,sub_self,zero_mul] at gamma
        exact hΓ ((mul_eq_zero.mp gamma.symm).resolve_left (mul_pos hw (sq_pos_of_pos hx)).ne')
      have hcert : IsSymmNonneg5 (blockCert p 1 q x a b) := by
        constructor
        · ext i j; fin_cases i <;> fin_cases j <;> rfl
        · intro i j; fin_cases i <;> fin_cases j <;> first
            | exact le_rfl | exact zero_le_one | exact hp.le | exact hq.le
            | exact hx.le | exact ha.le | exact hb.le
      apply block_positive hx hdp hep hw hu hv hΔ.ne hus hvs hγ
        ((eq_div_iff hΔ.ne).2 amul) ((eq_div_iff hΔ.ne).2 bmul) _ _ _ hcert hc
      · field_simp [hx.ne']; linear_combination -E.e02
      · field_simp [hx.ne']; linear_combination -E.e03
      · field_simp [hx.ne']; linear_combination -E.e13


private def blockOrder : Equiv.Perm (Fin 5) where
  toFun := ![0,1,2,4,3]
  invFun := ![0,1,2,4,3]
  left_inv := by decide
  right_inv := by decide

private theorem smul_blockCycle (s x d e w u v h : ℝ) :
    s • blockCycle x d e w u v h = blockCycle (s*x) (s*d) (s*e) (s*w) (s*u) (s*v) (s*h) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockCycle]

private theorem smul_blockCert (s p t q y a b : ℝ) :
    s • blockCert p t q y a b = blockCert (s*p) (s*t) (s*q) (s*y) (s*a) (s*b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockCert]

private theorem complete_cases {x d e w u v h p t q y a b : ℝ} {lam : Spec5}
    (hx : 0 < x) (hw : 0 < w) (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (ht : 0 < t)
    (hq : 0 < q) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hh : 0 ≤ h) (htr : 0 < d+e+h)
    (hc : blockCycle x d e w u v h*blockCert p t q y a b =
      blockCert p t q y a b*blockCycle x d e w u v h)
    (hspec : HasSpectrum5 (blockCycle x d e w u v h) lam) :
    ReflectRealizes lam ∨ HasPositiveConjugate (blockCycle x d e w u v h) := by
  let β := t⁻¹
  let α := β*y/x
  have hβ : 0 < β := inv_pos.mpr ht
  have hα : 0 < α := div_pos (mul_pos hβ hy) hx
  have hxy : α*x=β*y := div_mul_cancel₀ _ hx.ne'
  have ht1 : β*t=1 := inv_mul_cancel₀ ht.ne'
  have symm : (blockCycle x d e w u v h).IsSymm := by ext l k; fin_cases l <;> fin_cases k <;> rfl
  have hspec' := hspec.smul symm α
  rw [smul_blockCycle] at hspec'
  have result := complete_normalized (mul_pos hα hx) (mul_pos hα hw) (mul_pos hα hu)
    (mul_pos hα hv) (mul_pos hβ hp) (mul_pos hβ hq) (mul_pos hβ ha) (mul_pos hβ hb)
    (mul_nonneg hα.le hd) (mul_nonneg hα.le he) (mul_nonneg hα.le hh)
    (show 0 < α*d+α*e+α*h by linarith only [mul_pos hα htr]) (by
      rw [← ht1, ← smul_blockCycle,hxy,← smul_blockCert]
      simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hc,mul_comm α β]) hspec'
  rw [← smul_blockCycle] at result
  exact result.imp (ReflectRealizes.of_smul hα) (HasPositiveConjugate.of_smul hα)

set_option maxHeartbeats 2000000 in
/-- Section 5.4, including both missing-edge charts and the full certificate cycle. -/
theorem cycle_cases {d x q w : Spec5} {lam : Spec5}
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i)
    (h0 : d 0 = 0) (h1 : d 1 = 0) (hQ₀ : 0 < q 0) (hQ₁ : 0 < q 1)
    (hq2 : q 2 = 0) (hq3 : q 3 = 0) (hq4 : q 4 = 0)
    (hc : chordCycle5 d x * stdCycle5 q w = stdCycle5 q w * chordCycle5 d x)
    (hm : IsSymmNonneg5 (chordCycle5 d x)) (hs : HasSpectrum5 (chordCycle5 d x) lam)
    (ho : IsOrdered5 lam) (hl : StrictLowTrace lam) :
    ReflectRealizes lam ∨ HasPositiveConjugate (chordCycle5 d x) := by
  obtain ⟨A,B⟩ := cycle5_commutator_equations hc
  have a0 := A 0
  have b3 := B 3
  have b0 := B 0
  have b1 := B 1
  simp [h0,h1,hq2,hq4,show -(1 : Fin 5) = 4 from rfl,show -(2 : Fin 5) = 3 from rfl]
    at a0 b3 b0 b1
  by_cases hmiss : w 1 = 0
  · have hmiss' : w 4 = 0 := by simpa [hmiss,(hx 1).ne'] using b3
    obtain ⟨_,hsq,hM⟩ := missingEdge_of_commute hx hw h0 h1 hQ₀ hQ₁ hq2 hq3 hq4 hmiss hmiss' hc
    have hle := (missingEdge_third_le (hx 2) (hx 4) (hx 0) (hd 3) hsq (hM ▸ hs) ho).2
    have htr := hs.trace_eq
    have htrace : (chordCycle5 d x).trace=d 0+d 1+d 2+d 3+d 4 := by
      simp [Matrix.trace,chordCycle5,Fin.sum_univ_succ]; ring
    exfalso
    linarith only [hle,htrace,htr,hl.2,hd 0,hd 1,hd 2,hd 4]
  · have hwt := lt_of_le_of_ne (hw 1) (Ne.symm hmiss)
    by_cases hz : w 0 = 0
    · exact Or.inl ⟨_,missing_single_reflect hd hx h0 h1 hQ₀ hQ₁ hq2 hq3 hq4 hz hwt hc,hm,hs⟩
    · have heq : x 0 = x 1 := by
        apply (sq_eq_sq₀ (hx 0).le (hx 1).le).mp
        apply mul_right_cancel₀ hwt.ne'
        linear_combination -x 1*a0-x 0*b3
      have hwt' : w 4 = w 1 := by
        rw [heq] at a0
        apply mul_left_cancel₀ (hx 1).ne'
        linear_combination -a0
      have hw3 : 0 < w 3 := pos_of_mul_pos_right (show 0<x 2*w 3 by
        linarith only [b0,mul_pos (hx 0) hQ₁,mul_pos (hx 3) hwt]) (hx 2).le
      have hw2 : 0 < w 2 := pos_of_mul_pos_right (show 0<x 4*w 2 by
        linarith only [b1,mul_pos (hx 1) hQ₀,mul_nonneg (hx 3).le (hw 4)]) (hx 4).le
      let σ := blockOrder
      have hM : (chordCycle5 d x).submatrix σ σ =
          blockCycle (x 1) (d 2) (d 4) (x 3) (x 4) (x 2) (d 3) := by
        ext i j
        fin_cases i <;> fin_cases j <;> first | rfl | exact h0 | exact h1 | exact heq
      have hY : (stdCycle5 q w).submatrix σ σ = blockCert (q 0) (w 0) (q 1) (w 1) (w 2) (w 3) := by
        ext i j
        fin_cases i <;> fin_cases j <;> first | rfl | exact hq2 | exact hq3 | exact hq4 | exact hwt'
      have htr := hs.trace_eq
      have ht : 0 < d 2+d 4+d 3 := by
        simp [Matrix.trace,chordCycle5,Fin.sum_univ_succ,h0,h1] at htr
        linarith only [htr,hl.1]
      have H := complete_cases (hx 1) (hx 3) (hx 4) (hx 2) hQ₀
        (lt_of_le_of_ne (hw 0) (Ne.symm hz)) hQ₁ hwt hw2 hw3 (hd 2) (hd 4) (hd 3) ht
        (by rw [← hM,← hY]; exact commute_permute hc _) (lam := lam)
        (by rw [← hM,HasSpectrum5,charpoly_submatrix_equiv]; exact hs)
      rw [← hM] at H
      exact H.imp_right (HasPositiveConjugate.of_submatrix σ)

end Q2Adjacent

/-! ## The reduction for an arbitrary C pattern -/

private theorem card_permute_diag (Y : Mat) (σ : Equiv.Perm (Fin 5)) :
    (Finset.univ.filter (fun i => 0 < (Y.submatrix σ σ) i i)).card =
      (Finset.univ.filter (fun i => 0 < Y i i)).card := by
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · intro a _ b _ h
    exact σ.injective h
  · intro j hj
    exact ⟨σ.symm j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      simpa only [Matrix.submatrix_apply,σ.apply_symm_apply] using (Finset.mem_filter.mp hj).2⟩,σ.apply_symm_apply j⟩

private theorem chord_nonnegative {d x : Spec5} (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 < x i) :
    IsSymmNonneg5 (chordCycle5 d x) := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> first | exact hd _ | exact (hx _).le | exact le_rfl

private theorem two_canonical {d x q w : Spec5} {lam : Spec5}
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 < x i) (hq : ∀ i, 0 ≤ q i) (hw : ∀ i, 0 ≤ w i)
    (hc : chordCycle5 d x*stdCycle5 q w = stdCycle5 q w*chordCycle5 d x)
    (hp : ∀ i, d i*q i=0) (hs : HasSpectrum5 (chordCycle5 d x) lam)
    (ho : IsOrdered5 lam) (hl : StrictLowTrace lam) (hext : IsExtremeSpectrum5 lam)
    (hshape : (Finset.univ.filter (fun i => 0 < q i)) = {0,1} ∨
      (Finset.univ.filter (fun i => 0 < q i)) = {0,2}) : ReflectRealizes lam := by
  have hM := chord_nonnegative hd hx
  have hdiag (i : Fin 5) (h : 0 < q i) : d i=0 := (mul_eq_zero.mp (hp i)).resolve_right h.ne'
  let s := Finset.univ.filter (fun i => 0 < q i)
  have pos (i : Fin 5) (h : i ∈ s) : 0 < q i := (Finset.mem_filter.mp h).2
  have zero (i : Fin 5) (h : i ∉ s) : q i=0 :=
    le_antisymm (le_of_not_gt (fun hq => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩))) (hq i)
  rcases hshape with ha | hn
  · change s = _ at ha
    have q0 := pos 0 (by rw [ha]; decide)
    have q1 := pos 1 (by rw [ha]; decide)
    have H := Q2Adjacent.cycle_cases hd hx hw (hdiag 0 q0) (hdiag 1 q1) q0 q1
      (zero 2 (by rw [ha]; decide)) (zero 3 (by rw [ha]; decide)) (zero 4 (by rw [ha]; decide))
      hc hM hs ho hl
    exact H.elim id (fun h => False.elim ((h.not_extreme hM.1 hs) hext))
  · change s = _ at hn
    have q0 := pos 0 (by rw [hn]; decide)
    have q2 := pos 2 (by rw [hn]; decide)
    have d0 := hdiag 0 q0
    have d2 := hdiag 2 q2
    have q1 := zero 1 (by rw [hn]; decide)
    have q3 := zero 3 (by rw [hn]; decide)
    have q4 := zero 4 (by rw [hn]; decide)
    have eqM : chordCycle5 d x = Q2Nonadjacent.matrix (d 1) (d 3) (d 4)
      (x 1) (x 4) (x 2) (x 0) (x 3) := by simp [chordCycle5,Q2Nonadjacent.matrix,d0,d2]
    have eqY : stdCycle5 q w = Q2Nonadjacent.certificate (q 0) (q 2) (w 0) (w 1) (w 2) (w 3) (w 4) := by
      simp [stdCycle5,cycle5,Q2Nonadjacent.certificate,q1,q3,q4]
    have ht := hs.trace_eq
    simp [Matrix.trace,chordCycle5,Fin.sum_univ_succ,d0,d2] at ht
    have H := Q2Nonadjacent.cycle_cases (hd 1) (hd 3) (hd 4) (by linarith only [ht,hl.1])
      (hx 1) (hx 4) (hx 2) (hx 0) (hx 3) q0 q2 (hw 0) (hw 1) (hw 3) (by rwa [← eqM,← eqY])
    rw [← eqM] at H
    exact H.elim (fun hr => ⟨_,hr,hM,hs⟩) (fun h => False.elim ((h.not_extreme hM.1 hs) hext))

private theorem two_chord {d x : Spec5} {Y : Mat} {lam : Spec5}
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 < x i) (hy : IsSymmNonneg5 Y)
    (hc : chordCycle5 d x*Y=Y*chordCycle5 d x) (hp : ∀ i j, chordCycle5 d x i j * Y i j=0)
    (hs : HasSpectrum5 (chordCycle5 d x) lam) (ho : IsOrdered5 lam) (hl : StrictLowTrace lam)
    (hext : IsExtremeSpectrum5 lam) (hn : (Finset.univ.filter (fun i => 0 < Y i i)).card=2) :
    ReflectRealizes lam := by
  classical
  let q (i : Fin 5) := Y i i
  let w (i : Fin 5) := Y i (i+1)
  let s := Finset.univ.filter (fun i => 0 < q i)
  have classif : ∀ S : Finset (Fin 5), S.card=2 → ∃ k : Fin 5,
      Finset.univ.filter (fun i => rotation5 k i ∈ S) = {0,1} ∨
      Finset.univ.filter (fun i => rotation5 k i ∈ S) = {0,2} := by decide
  obtain ⟨k,hk⟩ := classif s hn
  let σ := rotation5 k
  have hM := chordCycle5_rotate d x k
  have hY : Y.submatrix σ σ = stdCycle5 (q ∘ σ) (w ∘ σ) := by
    have shape : Y=stdCycle5 q w := cycle5_certificate_shape hx hy.1 hp
    exact (congrArg (fun A : Mat => A.submatrix σ σ) shape).trans (stdCycle5_rotate q w k)
  refine two_canonical (d := d ∘ σ) (x := x ∘ σ) (q := q ∘ σ) (w := w ∘ σ)
    (fun _ => hd _) (fun _ => hx _) (fun _ => hy.2 _ _) (fun _ => hy.2 _ _) ?_ ?_ ?_ ho hl hext ?_
  · rw [← hM,← hY]; exact commute_permute hc _
  · intro i
    have diag (j : Fin 5) : chordCycle5 d x j j = d j := by fin_cases j <;> rfl
    simpa only [Function.comp_apply,q,diag] using hp (σ i) (σ i)
  · rw [← hM,HasSpectrum5,charpoly_submatrix_equiv]; exact hs
  · simpa [s,σ,Function.comp_def] using hk

/-- Section 5 for an arbitrary complete cycle in standard matrix-cycle order. -/
theorem stdCycle5_at_most_two_cert_diag {d a : Spec5} {M Y : Mat} {lam : Spec5}
    (hM : M=stdCycle5 d a) (hd : ∀ i, 0 ≤ d i) (ha : ∀ i, 0 < a i)
    (hs : HasSpectrum5 M lam) (ho : IsOrdered5 lam) (hl : StrictLowTrace lam)
    (hext : IsExtremeSpectrum5 lam) (hn : Y ≠ 0) (hy : IsSymmNonneg5 Y) (hc : M*Y=Y*M)
    (hp : ∀ i j, M i j * Y i j=0) :
    ReflectRealizes lam ∨ 3 ≤ (Finset.univ.filter (fun i => 0 < Y i i)).card := by
  classical
  subst M
  let s := Finset.univ.filter (fun i => 0 < Y i i)
  by_cases large : 3 ≤ s.card
  · exact Or.inr large
  left
  have hm := stdCycle5_nonneg hd ha
  by_cases empty : s.card=0
  · have hz (i : Fin 5) : Y i i=0 := le_antisymm (le_of_not_gt (fun hi => by
      have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      simp [Finset.card_eq_zero.mp empty] at hmem)) (hy.2 i i)
    exact False.elim (((cycle5_q0_positive rfl hd ha (hs.trace_eq.trans_gt hl.1) hn hy hc hp hz).not_extreme hm.1 hs) hext)
  by_cases single : s.card=1
  · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp single
    have hunique : ∃! i, 0 < Y i i := by
      refine ⟨j,(Finset.mem_filter.mp (show j ∈ s by simp [hj])).2,?_⟩
      intro i hi
      have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      simpa [hj] using hmem
    exact ⟨_,cycle5_q1_reflect hd ha hy hc hp hunique,hm,hs⟩
  let σ := certificateCycleOrder
  have hM := stdCycle5_certificate_order d a
  refine two_chord (d := d ∘ σ) (x := ![a 2,a 4,a 1,a 3,a 0]) (Y := Y.submatrix σ σ)
    (fun _ => hd _) (by intro i; fin_cases i <;> exact ha _)
    ⟨hy.1.submatrix _,fun _ _ => hy.2 _ _⟩ ?_ ?_ ?_ ho hl hext ?_
  · rw [← hM]; exact commute_permute hc _
  · rw [← hM]; exact fun i j => hp _ _
  · rw [← hM,HasSpectrum5,charpoly_submatrix_equiv]; exact hs
  · rw [card_permute_diag]; change s.card=2; omega

/-- Master reduction for the C pattern. Every extreme strict-low-trace list
with at most two positive certificate diagonals admits a reflection cycle. -/
theorem cycle5_at_most_two_cert_diag {M Y : Mat} {lam : Spec5}
    (hC : ZeroPatternC M) (hm : IsSymmNonneg5 M) (hs : HasSpectrum5 M lam)
    (ho : IsOrdered5 lam) (hl : StrictLowTrace lam) (hext : IsExtremeSpectrum5 lam)
    (hn : Y ≠ 0) (hy : IsSymmNonneg5 Y) (hc : M*Y=Y*M) (hp : ∀ i j, M i j * Y i j=0) :
    (∃ M', IsReflectCycle5 M' ∧ IsSymmNonneg5 M' ∧ HasSpectrum5 M' lam) ∨
      3 ≤ (Finset.univ.filter (fun i => 0 < Y i i)).card := by
  obtain ⟨σ,d,a,hd,ha,hM⟩ := hC.exists_stdCycle5 hm.1
  have H := stdCycle5_at_most_two_cert_diag (Y := Y.submatrix σ σ) hM hd ha
    (show HasSpectrum5 (M.submatrix σ σ) lam from (charpoly_submatrix_equiv M σ).trans hs)
    ho hl hext (nonzero_permute hn σ) ⟨hy.1.submatrix _,fun _ _ => hy.2 _ _⟩
    (commute_permute hc σ) (fun i j => hp _ _)
  rwa [card_permute_diag] at H

/-- In the other branch of the reduction the matrix has one or two positive diagonals. -/
theorem cycle5_positive_diagonal_count {M Y : Mat} (hm : IsSymmNonneg5 M) (ht : 0 < M.trace)
    (hp : ∀ i j, M i j * Y i j=0)
    (hn : 3 ≤ (Finset.univ.filter (fun i => 0 < Y i i)).card) :
    1 ≤ (Finset.univ.filter (fun i => 0 < M i i)).card ∧
      (Finset.univ.filter (fun i => 0 < M i i)).card ≤ 2 := by
  classical
  let s := Finset.univ.filter (fun i => 0 < M i i)
  let t := Finset.univ.filter (fun i => 0 < Y i i)
  have hsub : s ⊆ tᶜ := by
    intro i hi
    have h := (mul_eq_zero.mp (hp i i)).resolve_left (Finset.mem_filter.mp hi).2.ne'
    simp [t,h]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_compl] at hle
  have hs : s.Nonempty := by
    by_contra hh
    have hz (i : Fin 5) : M i i=0 := le_antisymm (le_of_not_gt fun hi =>
      hh ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩) (hm.2 _ _)
    simp [Matrix.trace,Matrix.diag,hz] at ht
  have hpos := Finset.card_pos.mpr hs
  change 3 ≤ t.card at hn
  change 1 ≤ s.card ∧ s.card ≤ 2
  simp only [Fintype.card_fin] at hle
  omega

end Sniep5
