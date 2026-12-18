module

public import Sniep5.Spectrum

@[expose] public section

namespace Sniep5

open Matrix Polynomial

noncomputable section

namespace Fiedler

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A shear on an enlarged block matrix isolates the two selected roots.
The identity holds even when either selected root is repeated. -/
private theorem update_charpoly (M : Matrix ι ι ℝ) (U : Matrix ι κ ℝ)
    (D E : Matrix κ κ ℝ) (hg : Uᵀ * U = 1) (hd : Uᵀ * M = D * Uᵀ) :
    (M + U * E * Uᵀ).charpoly * D.charpoly = M.charpoly * (D+E).charpoly := by
  let T : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks 1 0 Uᵀ 1
  have ht : T.det ≠ 0 := by simp [T, det_fromBlocks_zero₁₂]
  have h : fromBlocks M (U * E) 0 (D+E) * T =
      T * fromBlocks (M + U * E * Uᵀ) (U * E) 0 D := by
    simp [T, fromBlocks_multiply, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hg, hd, add_comm]
  simpa using (charpoly_eq_of_mul_eq_mul ht h).symm

def frame (v : ι → ℝ) (w : κ → ℝ) : Matrix (ι ⊕ κ) (Fin 2) ℝ :=
  Sum.elim (fun i => ![v i, 0]) (fun i => ![0, w i])

omit [DecidableEq ι] [DecidableEq κ] in
theorem frame_gram (v : ι → ℝ) (w : κ → ℝ) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) :
    (frame v w)ᵀ * frame v w = 1 := by
  change ∑ i, v i * v i = 1 at hv
  change ∑ i, w i * w i = 1 at hw
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose, Fintype.sum_sum_type, frame,
    Sum.elim_inl, Sum.elim_inr]
  fin_cases i <;> fin_cases j <;> simp [hv,hw]

omit [DecidableEq ι] [DecidableEq κ] in
theorem frame_eigen (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a b : ℝ)
    (v : ι → ℝ) (w : κ → ℝ) (hv : A *ᵥ v = a • v) (hw : B *ᵥ w = b • w) :
    fromBlocks A 0 0 B * frame v w = frame v w * diagonal ![a,b] := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [ Fintype.sum_sum_type, frame, Sum.elim_inl, Sum.elim_inr]
  cases i with
  | inl i =>
    fin_cases j <;> simp [fromBlocks];
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv i
  | inr i =>
    fin_cases j <;> simp [fromBlocks];
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hw i

def coupled (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (v : ι → ℝ) (w : κ → ℝ) (c : ℝ) :=
  fromBlocks A (fun i j => c * v i * w j) (fun j i => c * w j * v i) B

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem coupled_eq (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (v : ι → ℝ) (w : κ → ℝ) (c : ℝ) :
    coupled A B v w c = fromBlocks A 0 0 B + frame v w * !![0,c;c,0] * (frame v w)ᵀ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  cases i <;> cases j <;> simp [coupled, fromBlocks, frame, mul_comm, mul_left_comm]

theorem coupling_charpoly (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm) (v : ι → ℝ) (w : κ → ℝ)
    (a b p q : ℝ) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (hAv : A *ᵥ v = a • v) (hBw : B *ᵥ w = b • w)
    (hqa : q ≤ a) (hap : a ≤ p) (hqb : q ≤ b) (hbp : b ≤ p) (hs : p+q=a+b) :
    let c := Real.sqrt ((p-a)*(p-b))
    (coupled A B v w c).charpoly * ((X-C a)*(X-C b)) =
      (A.charpoly*B.charpoly) * ((X-C p)*(X-C q)) := by
  let c := Real.sqrt ((p-a)*(p-b))
  let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![a,b]
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![0,c;c,0]
  have hde : D+E = !![a,c;c,b] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D,E,diagonal]
  have hd := congrArg Matrix.transpose (frame_eigen A B a b v w hAv hBw)
  simp only [transpose_mul, fromBlocks_transpose, transpose_zero, hA.eq, hB.eq,
    diagonal_transpose] at hd
  have h := update_charpoly (fromBlocks A 0 0 B) (frame v w) D E (frame_gram _ _ hv hw) hd
  rw [hde, (fiedler_block_charpoly p q a b hqa hap hqb hbp hs).2.2] at h
  simpa [coupled_eq, D, E, c, charpoly_diagonal, Fin.prod_univ_two] using h

theorem positive_direction {a b p q : ℝ} (ha : a ≤ p) (hb : b ≤ p)
    (hs : p+q=a+b) :
    let c := Real.sqrt ((p-a)*(p-b))
    ∃ z : Fin 2 → ℝ, (∀ i, 0 ≤ z i) ∧ z ⬝ᵥ z = 1 ∧ !![a,c;c,b] *ᵥ z = p • z := by
  dsimp only
  let x := Real.sqrt (p-b)
  let y := Real.sqrt (p-a)
  have hx : x^2 = p-b := Real.sq_sqrt (sub_nonneg.mpr hb)
  have hy : y^2 = p-a := Real.sq_sqrt (sub_nonneg.mpr ha)
  rw [Real.sqrt_mul (sub_nonneg.mpr ha)]
  by_cases he : p=q
  · have ea : a=p := by linarith
    have eb : b=p := by linarith
    subst a; subst b
    exact ⟨![1,0],by intro i; fin_cases i <;> norm_num,by norm_num [dotProduct,Fin.sum_univ_two],
      by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  let k := Real.sqrt (p-q)
  have hpos : 0 < p-q := by rcases lt_or_gt_of_ne he with h|h <;> linarith
  have hk : k ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have kk : k^2 = p-q := Real.sq_sqrt hpos.le
  refine ⟨![x/k,y/k], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> dsimp [x,y,k] <;> positivity
  · simp [dotProduct,Fin.sum_univ_two]
    field_simp
    nlinarith
  · change !![a,y*x;y*x,b] *ᵥ ![x/k,y/k] = _
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp
    · linear_combination x * hy
    · linear_combination y * hx

/-- A realization with a distinguished nonnegative unit eigenvector. -/
structure Block (n : ℕ) (p : ℝ) (f : ℝ[X]) where
  Index : Type
  [finite : Fintype Index]
  [dec : DecidableEq Index]
  card : Fintype.card Index = n
  M : Matrix Index Index ℝ
  v : Index → ℝ
  symm : M.IsSymm
  nonneg : ∀ i j, 0 ≤ M i j
  v_nonneg : ∀ i, 0 ≤ v i
  unit : v ⬝ᵥ v = 1
  eigen : M *ᵥ v = p • v
  poly : M.charpoly = (X-C p)*f

attribute [instance] Block.finite Block.dec

def single (p : ℝ) (hp : 0 ≤ p) : Block 1 p 1 where
  Index := Fin 1
  card := by simp
  M := diagonal fun _ => p
  v := fun _ => 1
  symm := isSymm_diagonal _
  nonneg := by intro i j; fin_cases i; fin_cases j; simpa
  v_nonneg := fun _ => zero_le_one
  unit := by simp [dotProduct]
  eigen := by ext; simp [Matrix.mulVec_diagonal]
  poly := by simp [charpoly_diagonal]

def couple {n m : ℕ} {a b p q : ℝ} {f g : ℝ[X]} (A : Block n a f) (B : Block m b g)
    (hqa : q ≤ a) (hap : a ≤ p) (hqb : q ≤ b) (hbp : b ≤ p) (hs : p+q=a+b) :
    Block (n+m) p ((X-C q)*f*g) := by
  let c := Real.sqrt ((p-a)*(p-b))
  let U := frame A.v B.v
  let M := coupled A.M B.M A.v B.v c
  let h := positive_direction hap hbp hs
  let z := h.choose
  have hz := h.choose_spec
  have gram : Uᵀ * U = 1 := frame_gram _ _ A.unit B.unit
  have act : M * U = U * !![a,c;c,b] := by
    have hde : diagonal ![a,b] + !![0,c;c,0] = !![a,c;c,b] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal]
    rw [← hde, Matrix.mul_add]
    dsimp only [M]
    rw [coupled_eq, Matrix.add_mul, frame_eigen _ _ _ _ _ _ A.eigen B.eigen]
    change _ + U * _ * Uᵀ * U = _
    rw [Matrix.mul_assoc (U * _) Uᵀ U, gram, Matrix.mul_one]
  refine { Index := A.Index ⊕ B.Index, card := by simp [A.card, B.card],
           M := M, v := U *ᵥ z, symm := ?_, nonneg := ?_, v_nonneg := ?_,
           unit := ?_, eigen := ?_, poly := ?_ }
  · ext (i|i) (j|j) <;> rw [Matrix.transpose_apply]
    all_goals first | exact congrFun (congrFun A.symm.eq _) _ | exact congrFun (congrFun B.symm.eq _) _
                    | (dsimp [M,coupled,fromBlocks]; ring)
  · intro i j; cases i <;> cases j
    all_goals first | exact A.nonneg _ _ | exact B.nonneg _ _
                    | exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (A.v_nonneg _)) (B.v_nonneg _)
                    | exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (B.v_nonneg _)) (A.v_nonneg _)
  · intro i; cases i <;> simp [U,frame,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    · exact mul_nonneg (A.v_nonneg _) (hz.1 _)
    · exact mul_nonneg (B.v_nonneg _) (hz.1 _)
  · rw [← dotProduct_transpose_mulVec U z (U *ᵥ z), mulVec_mulVec, gram, one_mulVec]
    exact hz.2.1
  · rw [mulVec_mulVec, act, ← mulVec_mulVec, show !![a,c;c,b] *ᵥ z = p • z from hz.2.2,
      Matrix.mulVec_smul]
  · have eq := coupling_charpoly A.M B.M A.symm B.symm A.v B.v a b p q A.unit B.unit
      A.eigen B.eigen hqa hap hqb hbp hs
    rw [A.poly,B.poly] at eq
    apply mul_right_cancel₀ (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b))
    exact eq.trans (by ring)

def factors (xs : List ℝ) : ℝ[X] := (xs.map (fun x => X - C x)).prod

@[simp] theorem factors_nil : factors [] = 1 := rfl
@[simp] theorem factors_cons (x : ℝ) (xs : List ℝ) :
    factors (x :: xs) = (X-C x)*factors xs := rfl

/-- Successively couple the reduced positive root to a zero scalar. -/
def one_positive (p : ℝ) (xs : List ℝ) (hn : ∀ x ∈ xs, x ≤ 0)
    (hs : 0 ≤ p + xs.sum) : Block (xs.length+1) p (factors xs) := by
  induction xs generalizing p with
  | nil => exact single p (by simpa using hs)
  | cons q xs ih =>
    have hq := hn q (by simp)
    have htail : ∀ x ∈ xs, x ≤ 0 := fun x hx => hn x (List.mem_cons_of_mem q hx)
    have hr : 0 ≤ p+q+xs.sum := by simpa [add_assoc] using hs
    have nonpos (ys : List ℝ) (hy : ∀ y ∈ ys, y ≤ 0) : ys.sum ≤ 0 := by
      induction ys with
      | nil => simp
      | cons y ys ind => exact add_nonpos (hy y (by simp)) (ind (fun z hz => hy z (by simp [hz])))
    have hsum := nonpos xs htail
    have block := ih (p+q) htail hr
    simpa using couple block (single 0 le_rfl) (q := q) (p := p)
      (by linarith) (by linarith) hq (by linarith) (by ring)

/-- Append a nonnegative scalar by a block diagonal sum. -/
def append {n : ℕ} {p q : ℝ} {f : ℝ[X]} (A : Block n p f) (hq : 0 ≤ q) (hqp : q ≤ p) :
    Block (n+1) p ((X-C q)*f) := by
  simpa using couple A (single q hq) hqp le_rfl le_rfl hqp rfl

def four_roots (p q r s : ℝ) (hpq : q ≤ p) (hqr : r ≤ q) (hrs : s ≤ r)
    (hper : |s| ≤ p) (hs : 0 ≤ p+q+r+s) : Block 4 p (factors [q,r,s]) := by
  have hp := (abs_nonneg s).trans hper
  have hps := (neg_le_abs s).trans hper
  by_cases hs0 : 0 ≤ s
  · simpa [factors] using append (append (append (single p hp) hs0 (hrs.trans (hqr.trans hpq)))
      (hs0.trans hrs) (hqr.trans hpq)) (hs0.trans (hrs.trans hqr)) hpq
  have two (a z : ℝ) (hz : z ≤ 0) (haz : 0 ≤ a+z) : Block 2 a (X-C z) := by
    simpa [factors] using one_positive a [z] (by simpa) (by simpa)
  by_cases hr0 : 0 ≤ r
  · simpa [factors,mul_assoc] using append (append (two p s (by linarith) (by linarith))
      hr0 (hqr.trans hpq)) (hr0.trans hqr) hpq
  by_cases hq0 : q ≤ 0
  · exact one_positive p [q,r,s] (by simpa using And.intro hq0 ⟨by linarith,by linarith⟩)
      (by simpa [add_assoc] using hs)
  let a := max q (-s)
  let b := p+q-a
  have ha : a ≤ p := max_le hpq hps
  have aq : q ≤ a := le_max_left ..
  have sa : -s ≤ a := le_max_right ..
  have br : 0 ≤ b+r := by dsimp [b,a]; rcases le_total q (-s) with h|h <;> simp [h] <;> linarith
  have B := couple (two a s (by linarith) (by linarith)) (two b r (by linarith) br)
    (p := p) aq ha (by dsimp [b]; linarith) (by dsimp [b]; linarith) (by dsimp [b]; ring)
  simpa [factors, mul_comm, mul_assoc, mul_left_comm] using B

theorem Block.realizes {f : ℝ[X]} {lam : Spec5} (B : Block 5 (lam 0) f)
    (h : (X-C (lam 0))*f = spectrumPolynomial lam) : RealizableSpec5 lam := by
  let e := Fintype.equivFinOfCardEq B.card
  refine ⟨Matrix.reindex e e B.M, ⟨B.symm.submatrix _,fun i j => B.nonneg _ _⟩, ?_⟩
  exact (Matrix.charpoly_reindex e B.M).trans (B.poly.trans h)

end Fiedler

end

end Sniep5
