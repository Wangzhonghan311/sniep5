module

public import Sniep5.HAndQ0Identities
public import Sniep5.SecondOrderPositivity
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # Exclusion of the H pattern

Section 4 of the manuscript. The certificate equations leave two cases.
Reflection gives three directions below the trace, while the zero-diagonal
reduction gives three negative eigenvalues before diagonal perturbation.
-/

@[expose] public section

namespace Sniep5

open Matrix
open scoped BigOperators

local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ

/-- The H realization in the order of the complementary path. -/
def stdH (a b c d e f p r h : ℝ) : Mat :=
  !![0, 0, a, b, c; 0, p, 0, d, e; a, 0, h, 0, f; b, d, 0, r, 0; c, e, f, 0, 0]

theorem stdH_isSymm (a b c d e f p r h : ℝ) : (stdH a b c d e f p r h).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem stdH_trace (a b c d e f p r h : ℝ) :
    (stdH a b c d e f p r h).trace = p + r + h := by
  simp [Matrix.trace, stdH, Fin.sum_univ_succ]
  ring

private def hPathOrder : Equiv.Perm (Fin 5) where
  toFun := ![1, 2, 3, 0, 4]
  invFun := ![3, 0, 1, 2, 4]
  left_inv := by decide
  right_inv := by decide

/-- Reorder a symmetric H realization by the complementary path. -/
theorem ZeroPatternH.exists_stdH {A : Mat} (hA : A.IsSymm) (hH : ZeroPatternH A) :
    ∃ (σ : Equiv.Perm (Fin 5)) (a b c d e f p r h : ℝ),
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧ 0 < p ∧ 0 < r ∧ 0 ≤ h ∧
      A.submatrix σ σ = stdH a b c d e f p r h := by
  obtain ⟨σ, hs⟩ := hH
  let π := hPathOrder.trans σ
  let B := A.submatrix π π
  have symm (i j : Fin 5) : B j i = B i j := hA.apply _ _
  refine ⟨π, B 0 2, B 0 3, B 0 4, B 1 3, B 1 4, B 2 4, B 1 1, B 3 3, B 2 2,
    hs 1 3, hs 1 0, hs 1 4, hs 2 0, hs 2 4, hs 3 4, hs 2 2, hs 0 0, hs 3 3, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact symm _ _
    | exact hs 1 1
    | exact hs 1 2
    | exact hs 2 1
    | exact hs 2 3
    | exact hs 3 2
    | exact hs 3 0
    | exact hs 0 3
    | exact hs 0 4
    | exact hs 4 0
    | exact hs 4 4

section Rayleigh

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

omit [DecidableEq n] in
private theorem orthogonal_sq [DecidableEq m] {Q : Matrix n m ℝ} (hQ : Qᵀ * Q = 1) (x : m → ℝ) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
  rw [← vecMul_transpose Q x, ← dotProduct_mulVec, vecMul_transpose,
    mulVec_mulVec, hQ, one_mulVec]

private theorem diagonal_rayleigh (D : n → ℝ) (x : n → ℝ) :
    x ⬝ᵥ (diagonal D *ᵥ x) = ∑ i, D i * x i ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq n] in
private theorem conjugate_rayleigh (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : m → ℝ) :
    x ⬝ᵥ ((Bᵀ * A * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem diagonal_rayleigh_ge {D : n → ℝ} {x : n → ℝ} {t : ℝ}
    (h : ∀ i, x i ≠ 0 → t ≤ D i) :
    t * (x ⬝ᵥ x) ≤ x ⬝ᵥ (diagonal D *ᵥ x) := by
  rw [diagonal_rayleigh, dotProduct, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : x i = 0
  · simp [hi]
  · simpa [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg (x i))

/-- The dimension argument in the min-max principle. An injective family of
strictly sublevel directions needs at least as many available sublevel
eigenvalue slots as its dimension. The set may overestimate those slots. -/
theorem card_le_of_rayleigh_lt_of_diagonalization
    {A Q : Matrix n n ℝ} {lam : n → ℝ} {t : ℝ}
    (hQ : Qᵀ * Q = 1) (hA : A = Qᵀ * diagonal lam * Q)
    (s : Finset n) (hs : ∀ i ∉ s, t ≤ lam i)
    (B : Matrix n m ℝ)
    (hneg : ∀ x ≠ 0, (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) < t * ((B *ᵥ x) ⬝ᵥ (B *ᵥ x))) :
    Fintype.card m ≤ s.card := by
  let L := (LinearMap.funLeft ℝ ℝ (fun i : s => (i : n))).comp (Q.mulVecLin.comp B.mulVecLin)
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    change (fun i : s => (Q *ᵥ (B *ᵥ x)) i) = 0 at hx
    by_contra hne
    have hupper := hneg x hne
    have hlower := diagonal_rayleigh_ge (x := Q *ᵥ (B *ᵥ x)) (D := lam) (t := t) fun i hi =>
      hs i fun his => hi (congrFun hx ⟨i, his⟩)
    rw [← conjugate_rayleigh, ← hA, orthogonal_sq hQ] at hlower
    exact (not_lt_of_ge hlower) hupper
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- The third-eigenvalue upper bound from any three independent directions
with Rayleigh quotient strictly below the given threshold. -/
theorem HasSpectrum5.third_lt_of_rayleigh_lt {A : Mat} {lam : Spec5} {t : ℝ}
    (hA : HasSpectrum5 A lam) (hs : A.IsSymm) (ho : IsOrdered5 lam)
    (B : Matrix (Fin 5) (Fin 3) ℝ)
    (hneg : ∀ x ≠ 0, (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) < t * ((B *ᵥ x) ⬝ᵥ (B *ᵥ x))) :
    lam 2 < t := by
  by_contra! ht
  obtain ⟨Q, hQ, hD⟩ := hA.orthogonal_diagonalization hs
  have hi : ∀ i ∉ ({3,4} : Finset (Fin 5)), t ≤ lam i := by
    intro i hi
    fin_cases i
    · exact ht.trans (ho.2.1.trans ho.1)
    · exact ht.trans ho.2.1
    · exact ht
    · simp at hi
    · simp at hi
  have := card_le_of_rayleigh_lt_of_diagonalization hQ hD _ hi B hneg
  simp at this

/-- The upper Cauchy interlacing bound at the bottom of a three-dimensional
compression. The hypothesis bounds the compressed Rayleigh quotient above. -/
theorem HasSpectrum5.third_le_of_compression {A : Mat} {lam : Spec5} {t : ℝ}
    (hA : HasSpectrum5 A lam) (hs : A.IsSymm) (ho : IsOrdered5 lam)
    (B : Matrix (Fin 5) (Fin 3) ℝ) (hB : Bᵀ * B = 1)
    (hupper : ∀ x, x ⬝ᵥ ((Bᵀ * A * B) *ᵥ x) ≤ t * (x ⬝ᵥ x)) :
    lam 2 ≤ t := by
  by_contra! ht
  apply lt_irrefl (lam 2)
  apply hA.third_lt_of_rayleigh_lt hs ho B
  intro x hx
  have hnorm : 0 < x ⬝ᵥ x := by simpa using dotProduct_self_star_pos_iff.mpr hx
  rw [← conjugate_rayleigh, orthogonal_sq hB]
  exact (hupper x).trans_lt (mul_lt_mul_of_pos_right ht hnorm)

private theorem hermitian_frame {A : Matrix n n ℝ} (H : A.IsHermitian) :
    ∃ Q : Matrix n n ℝ, Qᵀ * Q = 1 ∧ A = Qᵀ * diagonal H.eigenvalues * Q := by
  let U : Matrix n n ℝ := H.eigenvectorUnitary
  refine ⟨Uᵀ, ?_, ?_⟩
  · simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self H.eigenvectorUnitary
  · simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using H.spectral_theorem

/-- Cauchy interlacing in threshold form. A compression has at most as many
eigenvalues strictly below the threshold as the ambient matrix. The set
of ambient slots may include additional eigenvalues. -/
theorem card_eigenvalues_lt_compression_le_of_diagonalization [DecidableEq m]
    {A Q : Matrix n n ℝ} {lam : n → ℝ} {t : ℝ}
    (hQ : Qᵀ * Q = 1) (hA : A = Qᵀ * diagonal lam * Q)
    (s : Finset n) (hs : ∀ i ∉ s, t ≤ lam i)
    (B : Matrix n m ℝ) (hB : Bᵀ * B = 1) (C : (Bᵀ * A * B).IsHermitian) :
    (Finset.univ.filter (fun i => Matrix.IsHermitian.eigenvalues C i < t)).card ≤ s.card := by
  classical
  obtain ⟨R, hR, hC⟩ := hermitian_frame C
  have hRt : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
  let J := Finset.univ.filter (fun i => Matrix.IsHermitian.eigenvalues C i < t)
  let E : Matrix m J ℝ := Matrix.of fun i j => if i = (j : m) then 1 else 0
  have hin (x : J → ℝ) (i : J) : (E *ᵥ x) i = x i := by
    simp only [E, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hij : (i : m) ≠ (j : m) := fun he => hji (Subtype.ext he.symm)
      simp [hij]
    · simp
  have hout (x : J → ℝ) (i : m) (hi : i ∉ J) : (E *ᵥ x) i = 0 := by
    simp [E, Matrix.mulVec, dotProduct, show ∀ j : J, i ≠ (j : m) from
      fun j he => hi (he.symm ▸ j.property)]
  have hdim := card_le_of_rayleigh_lt_of_diagonalization hQ hA s hs (B * (Rᵀ * E)) (by
    intro x hx
    let w := Rᵀ *ᵥ (E *ᵥ x)
    change ((B * (Rᵀ * E)) *ᵥ x) ⬝ᵥ _ < t * _
    simp only [← mulVec_mulVec]
    change (B *ᵥ w) ⬝ᵥ (A *ᵥ (B *ᵥ w)) < t * ((B *ᵥ w) ⬝ᵥ (B *ᵥ w))
    rw [← conjugate_rayleigh, orthogonal_sq hB, hC, conjugate_rayleigh, ← orthogonal_sq hR w]
    have he : R *ᵥ w = E *ᵥ x := by
      rw [show w = Rᵀ *ᵥ (E *ᵥ x) from rfl, mulVec_mulVec, hRt, one_mulVec]
    rw [he, diagonal_rayleigh, dotProduct, Finset.mul_sum]
    have hx' : ∃ i, x i ≠ 0 := by
      by_contra! hzero
      exact hx (funext hzero)
    obtain ⟨j, hj⟩ := hx'
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i ∈ J
      · have hi' : Matrix.IsHermitian.eigenvalues C i < t := (Finset.mem_filter.mp hi).2
        simpa only [pow_two] using mul_le_mul_of_nonneg_right hi'.le (mul_self_nonneg ((E *ᵥ x) i))
      · simp [hout x i hi]
    · refine ⟨(j : m), Finset.mem_univ _, ?_⟩
      have hj' : Matrix.IsHermitian.eigenvalues C j < t := (Finset.mem_filter.mp j.property).2
      rw [hin]
      simpa only [pow_two] using mul_lt_mul_of_pos_right hj' (mul_self_pos.mpr hj))
  simpa only [Fintype.card_coe] using hdim

end Rayleigh

private theorem quadratic2_nonneg {A B D u v : ℝ} (hA : 0 < A)
    (hdet : B ^ 2 ≤ A * D) : 0 ≤ A*u^2 + 2*B*u*v + D*v^2 := by
  apply nonneg_of_mul_nonneg_left _ hA
  calc
    0 ≤ (A*u+B*v)^2 + (A*D-B^2)*v^2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
    _ = _ := by ring

private theorem quadratic2_pos {A B D u v : ℝ} (hA : 0 < A)
    (hdet : B ^ 2 < A * D) (hne : u ≠ 0 ∨ v ≠ 0) :
    0 < A*u^2 + 2*B*u*v + D*v^2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · have hu := hne.resolve_right (not_not_intro rfl)
    simpa using mul_pos hA (sq_pos_of_ne_zero hu)
  · apply pos_of_mul_pos_left _ hA.le
    calc
      0 < (A*u+B*v)^2 + (A*D-B^2)*v^2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hv))
      _ = _ := by ring

private theorem reverse_stdH (a b c d e f p r h : ℝ) :
    (stdH a b c d e f p r h).submatrix Fin.revPerm Fin.revPerm = stdH f e c d b a r p h := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem stdH_left_edge_sq {a b c d e f p r h : ℝ} {lam : Spec5}
    (hp : 0 < p) (hr : 0 < r) (hh : 0 ≤ h)
    (hs : HasSpectrum5 (stdH a b c d e f p r h) lam) (ho : IsOrdered5 lam)
    (ht : p+r+h < lam 2) : (p+r+h) * (p+r+h-h) < a^2 := by
  let τ := p+r+h
  by_contra! hdet
  change a^2 ≤ τ * (τ-h) at hdet
  let B : Matrix (Fin 5) (Fin 3) ℝ := !![1,0,0; 0,1,0; 0,0,1; 0,0,0; 0,0,0]
  apply (not_le_of_gt ht)
  apply hs.third_le_of_compression (stdH_isSymm ..) ho B
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_succ]
  intro x
  rw [conjugate_rayleigh]
  have hv : B *ᵥ x = ![x 0, x 1, x 2, 0, 0] := by
    ext i
    fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [hv]
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hq := quadratic2_nonneg (u := x 0) (v := x 2) (B := -a) (D := τ-h) hτ (by linarith)
  have hp' : 0 ≤ (τ-p)*x 1^2 := mul_nonneg (by dsimp [τ]; linarith) (sq_nonneg _)
  change _ ≤ τ * _
  simp [stdH, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  nlinarith only [hq, hp']

private theorem stdH_edge_bounds {a b c d e f p r h : ℝ} {lam : Spec5}
    (hp : 0 < p) (hr : 0 < r) (hh : 0 ≤ h)
    (hs : HasSpectrum5 (stdH a b c d e f p r h) lam) (ho : IsOrdered5 lam)
    (ht : p+r+h < lam 2) :
    (p+r+h) * (p+r+h-h) < a^2 ∧ (p+r+h) * (p+r+h-h) < f^2 := by
  refine ⟨stdH_left_edge_sq hp hr hh hs ho ht, ?_⟩
  have hrev := charpoly_submatrix_equiv (stdH a b c d e f p r h) Fin.revPerm
  rw [reverse_stdH] at hrev
  have hf := stdH_left_edge_sq hr hp hh (hrev.trans hs) ho (by linarith : r+p+h < lam 2)
  simpa only [add_comm r p] using hf

private def hCertificate (q₀ v₀ v₁ k v₂ v₃ q₄ : ℝ) : Mat :=
  !![q₀,v₀,0,0,0; v₀,0,v₁,0,0; 0,v₁,k,v₂,0; 0,0,v₂,0,v₃; 0,0,0,v₃,q₄]

private theorem certificate_shape {a b c d e f p r h : ℝ} {Y : Mat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hp : 0 < p) (hr : 0 < r) (hy : Y.IsSymm)
    (hcomp : ∀ i j, stdH a b c d e f p r h i j * Y i j = 0) :
    Y = hCertificate (Y 0 0) (Y 0 1) (Y 1 2) (Y 2 2) (Y 2 3) (Y 3 4) (Y 4 4) := by
  have zero (i j : Fin 5) (hn : stdH a b c d e f p r h i j ≠ 0) : Y i j = 0 :=
    (mul_eq_zero.mp (hcomp i j)).resolve_left hn
  ext i j
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact hy.apply _ _
    | exact zero _ _ (by first | exact ha.ne' | exact hb.ne' | exact hc.ne' | exact hd.ne'
                               | exact he.ne' | exact hf.ne' | exact hp.ne' | exact hr.ne')

private structure HEquations (a b c d e f p r h q₀ v₀ v₁ k v₂ v₃ q₄ : ℝ) : Prop where
  e01 : a*v₁ = p*v₀
  e02 : a*(k-q₀)+b*v₂ = 0
  e03 : a*v₂+c*v₃-b*q₀-d*v₀ = 0
  e04 : b*v₃-e*v₀+c*(q₄-q₀) = 0
  e12 : -a*v₀+d*v₂+(p-h)*v₁ = 0
  e13 : e*v₃ = b*v₀
  e14 : d*v₃+e*q₄-c*v₀-f*v₁ = 0
  e23 : -d*v₁+f*v₃+(h-r)*v₂ = 0
  e24 : f*(q₄-k)-e*v₁ = 0
  e34 : r*v₃ = f*v₂

private theorem hEquations_of_commute {a b c d e f p r h q₀ v₀ v₁ k v₂ v₃ q₄ : ℝ}
    (hc : stdH a b c d e f p r h * hCertificate q₀ v₀ v₁ k v₂ v₃ q₄ =
      hCertificate q₀ v₀ v₁ k v₂ v₃ q₄ * stdH a b c d e f p r h) :
    HEquations a b c d e f p r h q₀ v₀ v₁ k v₂ v₃ q₄ := by
  have eq (i j : Fin 5) := congrArg (fun M : Mat => M i j) hc
  have h01 := eq 0 1
  have h02 := eq 0 2
  have h03 := eq 0 3
  have h04 := eq 0 4
  have h12 := eq 1 2
  have h13 := eq 1 3
  have h14 := eq 1 4
  have h23 := eq 2 3
  have h24 := eq 2 4
  have h34 := eq 3 4
  simp [stdH, hCertificate, Matrix.mul_apply, Fin.sum_univ_succ] at h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  constructor <;> linarith only [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]

private theorem HEquations.path_pos {a b c d e f p r h q₀ v₀ v₁ k v₂ v₃ q₄ : ℝ}
    (E : HEquations a b c d e f p r h q₀ v₀ v₁ k v₂ v₃ q₄)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hp : 0 < p) (hr : 0 < r)
    (h₀ : 0 ≤ v₀)
    (hne : hCertificate q₀ v₀ v₁ k v₂ v₃ q₄ ≠ 0) :
    0 < v₀ ∧ 0 < v₁ ∧ 0 < v₂ ∧ 0 < v₃ := by
  have v₀pos : 0 < v₀ := by
    by_contra! hz
    have zv₀ := le_antisymm hz h₀
    have zv₁ : v₁ = 0 := by
      have := E.e01
      rw [zv₀, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left ha.ne'
    have zv₂ : v₂ = 0 := by
      have := E.e12
      rw [zv₀, zv₁] at this
      simp at this
      exact this.resolve_left hd.ne'
    have zv₃ : v₃ = 0 := by
      have := E.e13
      rw [zv₀, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left he.ne'
    have zq₀ : q₀ = 0 := by
      have := E.e03
      rw [zv₀, zv₂, zv₃] at this
      simp at this
      rcases this with hb' | hq
      · exact (hb.ne' hb').elim
      · exact hq
    have zk : k = 0 := by
      have := E.e02
      rw [zq₀, zv₂] at this
      simp at this
      exact this.resolve_left ha.ne'
    have zq₄ : q₄ = 0 := by
      have := E.e24
      rw [zk, zv₁] at this
      simp at this
      exact this.resolve_left hf.ne'
    exact hne (by rw [zq₀, zv₀, zv₁, zk, zv₂, zv₃, zq₄]; ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have v₁pos : 0 < v₁ := (pos_of_mul_pos_left (by rw [mul_comm, E.e01]; positivity) ha.le)
  have v₃pos : 0 < v₃ := (pos_of_mul_pos_left (by rw [mul_comm, E.e13]; positivity) he.le)
  have v₂pos : 0 < v₂ := pos_of_mul_pos_left (by rw [mul_comm, ← E.e34]; positivity) hf.le
  exact ⟨v₀pos, v₁pos, v₂pos, v₃pos⟩

/-- The upper Weyl inequality at index 2 for a diagonal perturbation of a
real symmetric matrix. Each diagonal entry of the perturbation is bounded by `s`. -/
theorem HasSpectrum5.third_le_add_diagonal {A : Mat} {μ lam D : Spec5} {s : ℝ}
    (hA : HasSpectrum5 A μ) (hs : A.IsSymm) (ho : IsOrdered5 μ)
    (hSpec : HasSpectrum5 (A + diagonal D) lam) (hord : IsOrdered5 lam)
    (hD : ∀ i, D i ≤ s) : lam 2 ≤ μ 2 + s := by
  by_contra! hlt
  obtain ⟨Q, hQ, hQd⟩ := hA.orthogonal_diagonalization hs
  have hQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  let E : Matrix (Fin 5) (Fin 3) ℝ := !![0,0,0; 0,0,0; 1,0,0; 0,1,0; 0,0,1]
  let B := Qᵀ * E
  apply lt_irrefl (lam 2)
  apply hSpec.third_lt_of_rayleigh_lt (hs.add (isSymm_diagonal _)) hord B
  intro x hx
  let v := B *ᵥ x
  have hEv : E *ᵥ x = ![0, 0, x 0, x 1, x 2] := by
    ext i
    fin_cases i <;> simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hQv : Q *ᵥ v = E *ᵥ x := by
    rw [show v = (Qᵀ * E) *ᵥ x from rfl, mulVec_mulVec, ← Matrix.mul_assoc, hQt, Matrix.one_mul]
  have hnorm : 0 < v ⬝ᵥ v := by
    have hv : v ≠ 0 := by
      intro hz
      have hzero := hQv
      rw [hz, mulVec_zero, hEv] at hzero
      apply hx
      ext i
      fin_cases i
      · exact (congrFun hzero 2).symm
      · exact (congrFun hzero 3).symm
      · exact (congrFun hzero 4).symm
    simpa using dotProduct_self_star_pos_iff.mpr hv
  have hbase : v ⬝ᵥ (A *ᵥ v) ≤ μ 2 * (v ⬝ᵥ v) := by
    rw [hQd, conjugate_rayleigh, ← orthogonal_sq hQ v]
    have hneg := diagonal_rayleigh_ge (D := -μ) (x := Q *ᵥ v) (t := -μ 2) (by
      intro i hi
      rw [hQv, hEv] at hi
      fin_cases i
      · exact (hi rfl).elim
      · exact (hi rfl).elim
      · exact le_rfl
      · exact neg_le_neg ho.2.2.1
      · exact neg_le_neg (ho.2.2.2.trans ho.2.2.1))
    change _ ≤ _ ⬝ᵥ (diagonal (fun i => -μ i) *ᵥ _) at hneg
    rw [← diagonal_neg, neg_mulVec, dotProduct_neg, neg_mul] at hneg
    linarith only [hneg]
  have hpert : v ⬝ᵥ (diagonal D *ᵥ v) ≤ s * (v ⬝ᵥ v) := by
    have hneg := diagonal_rayleigh_ge (D := -D) (x := v) (t := -s)
      (fun i _ => neg_le_neg (hD i))
    change _ ≤ _ ⬝ᵥ (diagonal (fun i => -D i) *ᵥ _) at hneg
    rw [← diagonal_neg, neg_mulVec, dotProduct_neg, neg_mul] at hneg
    linarith only [hneg]
  change v ⬝ᵥ ((A + diagonal D) *ᵥ v) < lam 2 * (v ⬝ᵥ v)
  rw [add_mulVec, dotProduct_add]
  nlinarith only [hbase, hpert, mul_pos (sub_pos.mpr hlt) hnorm]

/-- Ordered spectral data, including the determinant with multiplicities. -/
theorem exists_ordered_spectrum_det (A : Mat) (hs : A.IsSymm) :
    ∃ μ : Spec5, IsOrdered5 μ ∧ HasSpectrum5 A μ ∧ A.det = ∏ i, μ i := by
  let H : A.IsHermitian := isHermitian_iff_isSymm.mpr hs
  let e : Fin (Fintype.card (Fin 5)) ≃ Fin 5 := Fintype.equivOfCardEq (Fintype.card_fin 5)
  let k := finCongr (Fintype.card_fin 5).symm
  let μ : Spec5 := fun i => H.eigenvalues₀ (k i)
  have hm : Antitone μ := H.eigenvalues₀_antitone.comp_monotone (fun _ _ hij => hij)
  have he (i : Fin 5) : H.eigenvalues ((k.trans e) i) = μ i := by
    change H.eigenvalues₀ (e.symm (e (k i))) = _
    simp [μ]
  refine ⟨μ, ⟨hm (by decide), hm (by decide), hm (by decide), hm (by decide)⟩, ?_, ?_⟩
  · rw [HasSpectrum5, H.charpoly_eq, spectrumPolynomial]
    exact (Fintype.prod_equiv (k.trans e) _ _ (fun i => by rw [he]; rfl)).symm
  · rw [H.det_eq_prod_eigenvalues]
    exact (Fintype.prod_equiv (k.trans e) _ _ (fun i => by rw [he]; rfl)).symm

/-- The four-vertex bipartite principal block has two eigenvalues of each sign
when its off-diagonal block, of determinant `b*e-c`, is invertible. -/
private theorem H_bipartite_sign_counts {b c e : ℝ} {N : Matrix (Fin 4) (Fin 4) ℝ}
    (hN : N = !![0,0,b,c; 0,0,1,e; b,1,0,0; c,e,0,0])
    (H : N.IsHermitian) (hbe : b*e < c) :
    (Finset.univ.filter (fun i => H.eigenvalues i < 0)).card = 2 ∧
    (Finset.univ.filter (fun i => 0 < H.eigenvalues i)).card = 2 := by
  let B (s : ℝ) : Matrix (Fin 4) (Fin 2) ℝ := !![1,0; 0,1; s*b,s; s*c,s*e]
  have hnorm (x : Fin 2 → ℝ) (hx : x ≠ 0) : 0 < (b*x 0+x 1)^2 + (c*x 0+e*x 1)^2 := by
    by_contra! h
    have hu : b*x 0+x 1 = 0 := by
      by_contra hu
      exact h.not_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _))
    have hv : c*x 0+e*x 1 = 0 := by
      by_contra hv
      exact h.not_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv))
    have hz : (c-b*e)*x 0 = 0 := by linear_combination hv-e*hu
    have hx₀ := (mul_eq_zero.mp hz).resolve_left (sub_pos.mpr hbe).ne'
    have hx₁ : x 1 = 0 := by simpa [hx₀] using hu
    apply hx
    ext i
    fin_cases i
    · exact hx₀
    · exact hx₁
  have hform (s : ℝ) (x : Fin 2 → ℝ) :
      (B s *ᵥ x) ⬝ᵥ (N *ᵥ (B s *ᵥ x)) = 2*s*((b*x 0+x 1)^2+(c*x 0+e*x 1)^2) := by
    have hB : B s *ᵥ x = ![x 0, x 1, s*(b*x 0+x 1), s*(c*x 0+e*x 1)] := by
      ext i
      fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
    rw [hB, hN]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  obtain ⟨Q, hQ, hdiag⟩ := hermitian_frame H
  let neg := Finset.univ.filter (fun i => H.eigenvalues i < 0)
  let pos := Finset.univ.filter (fun i => 0 < H.eigenvalues i)
  have hn := card_le_of_rayleigh_lt_of_diagonalization hQ hdiag neg (t := 0)
    (by intro i hi; exact le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    (B (-1)) (by
      intro x hx
      rw [hform, zero_mul]
      exact mul_neg_of_neg_of_pos (by norm_num) (hnorm x hx))
  have hdiag' : -N = Qᵀ * diagonal (fun i => -H.eigenvalues i) * Q := by
    rw [← diagonal_neg, Matrix.mul_neg, Matrix.neg_mul, ← hdiag]
  have hp := card_le_of_rayleigh_lt_of_diagonalization hQ hdiag' pos (t := 0)
    (by
      intro i hi
      exact neg_nonneg.mpr (le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    (B 1) (by
      intro x hx
      rw [neg_mulVec, dotProduct_neg, hform, zero_mul]
      exact neg_neg_of_pos (mul_pos (by norm_num) (hnorm x hx)))
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun i : Fin 4 => H.eigenvalues i < 0)
  have hsub : pos ⊆ Finset.univ.filter (fun i => ¬ H.eigenvalues i < 0) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt_of_ge ((Finset.mem_filter.mp hi).2).le⟩
  have hle := Finset.card_le_card hsub
  change neg.card + _ = _ at hsum
  change neg.card = 2 ∧ pos.card = 2
  simp only [Fintype.card_fin, Finset.card_univ] at hn hp hsum
  omega

private theorem H_zeroDiagonal_third_negative {a b c e f : ℝ}
    (ha : 0 < a) (hf : 0 < f) (hbe : b*e < c) :
    ∃ μ : Spec5, HasSpectrum5 (H_zeroDiagonal a b c e f) μ ∧ IsOrdered5 μ ∧ μ 2 < 0 := by
  let M : Mat := H_zeroDiagonal a b c e f
  have hM : M.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨μ, ho, hs, hdet⟩ := exists_ordered_spectrum_det M hM
  refine ⟨μ, hs, ho, ?_⟩
  -- Compress to the four vertices {0,1,3,4}.
  let B : Matrix (Fin 5) (Fin 4) ℝ := !![1,0,0,0; 0,1,0,0; 0,0,0,0; 0,0,1,0; 0,0,0,1]
  have hB : Bᵀ * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_succ]
  have hN : Bᵀ * M * B = !![0,0,b,c; 0,0,1,e; b,1,0,0; c,e,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, M, H_zeroDiagonal, Matrix.mul_apply, Fin.sum_univ_succ]
  have H : (Bᵀ * M * B).IsHermitian := by
    rw [hN, isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hsigns := H_bipartite_sign_counts hN H hbe
  have hfour : μ 3 < 0 := by
    by_contra! hz
    obtain ⟨Q, hQ, hdiag⟩ := hs.orthogonal_diagonalization hM
    have h := card_eigenvalues_lt_compression_le_of_diagonalization hQ hdiag
      ({4} : Finset (Fin 5)) (t := 0) (by
        intro i hi
        fin_cases i
        · exact hz.trans (ho.2.2.1.trans (ho.2.1.trans ho.1))
        · exact hz.trans (ho.2.2.1.trans ho.2.1)
        · exact hz.trans ho.2.2.1
        · exact hz
        · simp at hi) B hB H
    rw [hsigns.1] at h
    simp at h
  by_contra! hthird
  have hfifth := ho.2.2.2.trans_lt hfour
  have hprod : 0 ≤ ∏ i, μ i := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    exact mul_nonneg (hthird.trans (ho.2.1.trans ho.1))
      (mul_nonneg (hthird.trans ho.2.1) (mul_nonneg hthird (mul_nonneg_of_nonpos_of_nonpos hfour.le hfifth.le)))
  rw [← hdet, H_zero_diagonal_det] at hprod
  exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hbe))

private theorem H_zeroDiagonal_perturbation {a b c e f p r h : ℝ} {lam : Spec5}
    (ha : 0 < a) (hp : 0 < p) (hr : 0 < r) (hf : 0 < f) (heq : h = p+r)
    (hbe : b*e < c) (hs : HasSpectrum5 (stdH a b c 1 e f p r h) lam) (ho : IsOrdered5 lam) :
    lam 2 < h := by
  obtain ⟨μ, hμ, hμo, hμneg⟩ := H_zeroDiagonal_third_negative ha hf hbe
  have hM : H_zeroDiagonal a b c e f + diagonal ![0,p,h,r,0] = stdH a b c 1 e f p r h := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H_zeroDiagonal, stdH]
  have hSymm : (H_zeroDiagonal a b c e f : Mat).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hBound := hμ.third_le_add_diagonal hSymm hμo (hM ▸ hs) ho (s := h) (by
    intro i
    fin_cases i <;> first | exact le_rfl | (norm_num; linarith))
  linarith

private theorem stdH_reflection_conj (a b c d p h : ℝ) :
    P_reflᵀ * stdH a b c d b a p p h * P_refl =
      !![-c,-b,0,0,0; -b,p-d,0,0,0; 0,0,c,b,Real.sqrt 2*a;
         0,0,b,p+d,0; 0,0,Real.sqrt 2*a,0,h] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_refl, stdH, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> ring

private theorem reflection_odd_posDef {b c d p h : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hp : 0 < p) (hh : 0 ≤ h)
    (hb : b^2 ≤ (p+c-d)*(p+d-h)) :
    (let τ := 2*p+h
     (τ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![-c,-b; -b,p-d]).PosDef := by
  let τ := 2*p+h
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![τ+c,b; b,τ+d-p]
  have heq : τ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![-c,-b; -b,p-d] = K := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K]
    ring
  change (τ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![-c,-b; -b,p-d]).PosDef
  rw [heq]
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · rw [isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! hz
      apply hx
      ext i
      fin_cases i
      · exact hz.1
      · exact hz.2
    have hA : 0 < τ+c := by dsimp [τ]; linarith
    have hdet : b^2 < (τ+c)*(τ+d-p) := hb.trans_lt (sub_pos.mp (H_reflection_bound_pos p d h c hp hd hh hc))
    have hpos := quadratic2_pos hA hdet hne
    simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    nlinarith only [hpos]

private theorem reflection_third_lt {a b c d p h : ℝ} {lam : Spec5}
    (hc : 0 < c) (hd : 0 < d) (hp : 0 < p) (hh : 0 ≤ h)
    (hb : b^2 ≤ (p+c-d)*(p+d-h))
    (hs : HasSpectrum5 (stdH a b c d b a p p h) lam) (ho : IsOrdered5 lam) :
    lam 2 < 2*p+h := by
  let τ := 2*p+h
  let M := P_reflᵀ * stdH a b c d b a p p h * P_refl
  have hM : M.IsSymm := by
    rw [show M = _ from stdH_reflection_conj a b c d p h]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hspec : HasSpectrum5 M lam := (charpoly_orthogonal_conj _ _ P_refl_orthogonal).trans hs
  -- The two odd axes and the central even axis give three sublevel directions.
  -- The even axis has Rayleigh quotient h, which bounds the minimum of that block.
  let B : Matrix (Fin 5) (Fin 3) ℝ := !![1,0,0; 0,1,0; 0,0,0; 0,0,0; 0,0,1]
  apply hspec.third_lt_of_rayleigh_lt hM ho B
  intro x hx
  have hv : B *ᵥ x = ![x 0, x 1, 0, 0, x 2] := by
    ext i
    fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hA : 0 < τ+c := by dsimp [τ]; linarith
  have hdet : b^2 < (τ+c)*(τ+d-p) := hb.trans_lt (sub_pos.mp (H_reflection_bound_pos p d h c hp hd hh hc))
  have hhτ : 0 < τ-h := by dsimp [τ]; linarith
  have hform : 0 < (τ+c)*x 0^2 + 2*b*x 0*x 1 + (τ+d-p)*x 1^2 + (τ-h)*x 2^2 := by
    by_cases hz : x 2 = 0
    · have hxy : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra! heq
        apply hx
        ext i
        fin_cases i
        · exact heq.1
        · exact heq.2
        · exact hz
      have hv' : (![x 0, x 1] : Fin 2 → ℝ) ≠ 0 := by
        intro hzero
        exact hxy.elim (fun h => h (congrFun hzero 0)) (fun h => h (congrFun hzero 1))
      have hodd := (posDef_iff_dotProduct_mulVec.mp (reflection_odd_posDef hc hd hp hh hb)).2 hv'
      change 0 < star ![x 0, x 1] ⬝ᵥ ((τ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        !![-c,-b; -b,p-d]) *ᵥ ![x 0, x 1]) at hodd
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply] at hodd
      simp only [hz, ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, add_zero]
      nlinarith only [hodd]
    · exact add_pos_of_nonneg_of_pos (quadratic2_nonneg hA hdet.le)
        (mul_pos hhτ (sq_pos_of_ne_zero hz))
  rw [hv, show M = _ from stdH_reflection_conj a b c d p h]
  change _ < τ * _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  linarith only [hform]

private theorem reflection_certificate_bound {a b c d p h q x k : ℝ}
    (E : HEquations a b c d b a p p h q 1 x k x 1 q)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hk : 0 ≤ k) :
    b^2 ≤ (p+c-d)*(p+d-h) := by
  have hq : b*q = p+c-d := by linarith only [E.e01, E.e03]
  have ha' : a = x*(p+d-h) := by nlinarith only [E.e12]
  have h : x*((p+c-d)*(p+d-h)-b^2) = a*b*k := by
    calc
      _ = (b*q)*a - b^2*x := by rw [← hq, ha']; ring
      _ = _ := by linear_combination -b*E.e02
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by rw [h]; positivity) hx)

private theorem normalized_certificate_cases {a b c e f p r h q₀ x k T y q₄ : ℝ}
    (E : HEquations a b c 1 e f p r h q₀ 1 x k (T*y) T q₄)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hcomp : h*k = 0)
    (hx : 0 < x) (hy : 0 < y) (hT : 0 < T) (hxy : x+y < 1) :
    (a = f ∧ b = e ∧ p = r ∧ T = 1 ∧ x = y ∧ q₀ = q₄) ∨
      (h = p+r ∧ b*e < c) := by
  let D := (1-x^2)*(1-y^2)
  let U := a*x-f*T^2*y
  let F₁ := h*T*(1-x^2*y^2)-x*y*(T^2*(1-y^2)+1-x^2)
  let F₃ := h*x*y*(T^2*(1-x^2)-(1-y^2))-T*(x^2-y^2)*(1-x^2-y^2)
  have hx1 : 0 < 1-x^2 := by nlinarith [mul_pos (show 0 < 1-x by linarith) (show 0 < 1+x by linarith)]
  have hy1 : 0 < 1-y^2 := by nlinarith [mul_pos (show 0 < 1-y by linarith) (show 0 < 1+y by linarith)]
  have hD : 0 < D := mul_pos hx1 hy1
  have hsum : 0 < 1-x^2-y^2 := by
    have h := mul_pos (sub_pos.mpr hxy) (show 0 < 1+x+y by positivity)
    nlinarith only [h, mul_pos hx hy]
  have hp : p = a*x := by simpa [eq_comm] using E.e01
  have hr : r = f*y := by
    apply mul_right_cancel₀ hT.ne'
    linear_combination E.e34
  have haE : a*(1-x^2) = T*y-h*x := by
    have h := E.e12
    rw [hp] at h
    linear_combination -h
  have hfE : f*(T*(1-y^2)) = x-h*T*y := by
    have h := E.e23
    rw [hr] at h
    linear_combination h
  have haR := (eq_div_iff hx1.ne').2 haE
  have hfR := (eq_div_iff (mul_pos hT hy1).ne').2 hfE
  have h0 : a*(q₀-k) = b*T*y := by linear_combination -E.e02
  have he : e*T = b := by simpa using E.e13
  have h4 : f*T*(q₄-k) = b*x := by linear_combination T*E.e24+x*he
  have h03 : a*T*c-T*y*b^2-a*b*k = a-a^2*T*y := by
    linear_combination a*E.e03+b*h0
  have h14 : f*T^2*c-x*b^2-f*T*b*k = f*T^3-f^2*T^2*x := by
    linear_combination -f*T^2*E.e14+f*T*q₄*he+b*h4
  have hUc : U*c = a*f*(1-T^2) := by
    apply mul_left_cancel₀ hb.ne'
    dsimp [U]
    linear_combination a*f*T*E.e04+a*f*he-a*c*h4+f*T*c*h0
  by_cases hUz : U = 0
  · have hT1 : T = 1 := by
      have ht : T^2 = (1 : ℝ)^2 := by
        have h := hUc
        rw [hUz, zero_mul] at h
        have hz := (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero ha.ne' hf.ne')
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h | h
      · exact h
      · linarith
    have hprod : (x^2-y^2)*(x*y-h) = 0 := by
      calc
        _ = U*D := by
          dsimp [U, D]
          rw [haR, hfR, hT1]
          field_simp [hx1.ne', hy1.ne']
          ring
        _ = 0 := by rw [hUz, zero_mul]
    have hxy' : x = y := by
      suffices hsquare : x^2 = y^2 by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with h | h
        · exact h
        · linarith
      rcases mul_eq_zero.mp hprod with hsquare | hht
      · exact sub_eq_zero.mp hsquare
      · have hhxy : h = x*y := (sub_eq_zero.mp hht).symm
        have hhpos : 0 < h := hhxy ▸ mul_pos hx hy
        have hk0 := (mul_eq_zero.mp hcomp).resolve_left hhpos.ne'
        have haY : a = y := by
          apply mul_right_cancel₀ hx1.ne'
          rw [haE, hT1, hhxy]
          ring
        have hfX : f = x := by
          rw [hT1, hhxy, one_mul] at hfE
          apply mul_right_cancel₀ hy1.ne'
          linear_combination hfE
        have hcy : c-b^2 = 1-y^2 := by
          apply mul_left_cancel₀ hy.ne'
          rw [hT1, haY, hk0] at h03
          linear_combination h03
        have hcx : c-b^2 = 1-x^2 := by
          apply mul_left_cancel₀ hx.ne'
          rw [hT1, hfX, hk0] at h14
          linear_combination h14
        linarith only [hcy, hcx]
    have haf : a = f := by rw [haR, hfR, hT1, hxy']; simp
    have hbe : b = e := by rw [hT1, mul_one] at he; exact he.symm
    have hpr : p = r := by rw [hp, hr, haf, hxy']
    have hq : q₀ = q₄ := by
      rw [haf, hT1] at h0
      rw [hxy', hT1] at h4
      exact mul_left_cancel₀ hf.ne' (by linear_combination h0-h4)
    exact Or.inl ⟨haf, hbe, hpr, hT1, hxy', hq⟩
  -- The nonsingular system gives the cleared numerators for bk and b².
  have hJ : (b*k)*U = a^2*T*x*y-a*f*T^3+a*f*T-a*x-f^2*T^3*x*y+f*T^4*y := by
    dsimp [U] at hUc ⊢
    linear_combination T*hUc-x*h03+T*y*h14
  have hB : b^2*U = a*f*T*(-a*T*y+f*T*x-T^2+1) := by
    dsimp [U]
    linear_combination f*T*h03-a*h14
  have hhpos : 0 < h := by
    rcases hh.eq_or_lt with hz | hpos
    · have hJ0 : (b*k)*U = (-(1-x^2-y^2)*(T^2*(1-y^2)+1-x^2)/D)*U := by
        rw [hJ]
        dsimp [U, D]
        rw [haR, hfR, ← hz]
        field_simp [hx1.ne', hy1.ne', hT.ne']
        ring
      have hJneg : b*k < 0 := by
        rw [mul_right_cancel₀ hUz hJ0]
        apply div_neg_of_neg_of_pos _ hD
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos hsum) (by nlinarith only [mul_nonneg (sq_nonneg T) hy1.le, hx1])
      exact False.elim (hJneg.not_ge (mul_nonneg hb.le hk))
    · exact hpos
  have hk0 := (mul_eq_zero.mp hcomp).resolve_left hhpos.ne'
  have hfactor : (b*k)*D^2*U+F₁*F₃ = 0 :=
    H_factorization x y T h a f (b*k) U hT.ne' hx1.ne' hy1.ne' haR hfR hJ
  have hfactors : F₁*F₃ = 0 := by simpa [hk0] using hfactor
  have hsign : U*c = (a*f)*(1-T^2) := hUc
  have hTne : T^2 ≠ 1 := by
    intro ht
    rw [ht, sub_self, mul_zero] at hsign
    exact hUz ((mul_eq_zero.mp hsign).resolve_right hc.ne')
  have hcase : (1 < T^2 ∧ U < 0) ∨ (T^2 < 1 ∧ 0 < U) := by
    rcases lt_or_gt_of_ne hTne with hlt | hgt
    · have hp : 0 < U*c := hUc ▸ mul_pos (mul_pos ha hf) (sub_pos.mpr hlt)
      exact Or.inr ⟨hlt, pos_of_mul_pos_left hp hc.le⟩
    · have hn : U*c < 0 := hUc ▸ mul_neg_of_pos_of_neg (mul_pos ha hf) (sub_neg.mpr hgt)
      exact Or.inl ⟨hgt, neg_of_mul_neg_left hn hc.le⟩
  rcases mul_eq_zero.mp hfactors with hF₁ | hF₃
  · -- F₁ = 0 gives h = p+r and a negative zero-diagonal determinant.
    right
    have hfirst : F₁ = -T*D*(a*x+f*y-h) := by
      dsimp [F₁, D]
      rw [haR, hfR]
      field_simp [hx1.ne', hy1.ne', hT.ne']
      ring
    have hBalance : h = p+r := by
      rw [hp, hr]
      have h := (mul_eq_zero.mp (hfirst.symm.trans hF₁)).resolve_left (mul_ne_zero (neg_ne_zero.mpr hT.ne') hD.ne')
      linarith
    refine ⟨hBalance, ?_⟩
    let R := 1-x^2*y^2
    have hxylt : x*y < 1 := by nlinarith only [mul_pos hx hy, mul_pos (show 0 < 1-x by linarith) hy, hxy, hx]
    have hR : 0 < R := by
      dsimp [R]
      nlinarith only [mul_pos (sub_pos.mpr hxylt) (show 0 < 1+x*y by positivity)]
    have hhR : h*T*R = x*y*(T^2*(1-y^2)+1-x^2) := sub_eq_zero.mp hF₁
    have haS : a*(T*R) = y*(T^2-x^2) := by
      apply mul_left_cancel₀ hx1.ne'
      dsimp [R] at hhR ⊢
      linear_combination T*(1-x^2*y^2)*haE-x*hhR
    have hfS : f*(T*R) = x*(1-T^2*y^2) := by
      apply mul_left_cancel₀ hy1.ne'
      dsimp [R] at hhR ⊢
      linear_combination (1-x^2*y^2)*hfE-y*hhR
    have hUS : U*(T*R) = x*y*(T^2*y-x)*(T^2*y+x) := by
      dsimp [U]
      linear_combination x*haS-T^2*y*hfS
    have hdiff : (f*x-a*y)*(T*R) = x^2*(1+y^2)-T^2*y^2*(1+x^2) := by
      linear_combination x*hfS-y*haS
    have hdet : U*(b*e-c) = a*f*T*(f*x-a*y) := by
      apply mul_left_cancel₀ hT.ne'
      linear_combination b*U*he+hB-T*hUc
    have hxyPlus : 0 < x*y*(T^2*y+x) := by positivity
    have hTR := mul_pos hT hR
    have hcompare (hgt : x < T^2*y) :
        (f*x-a*y)*(T*R) < x*(x-y)*(1-x*y) := by
      rw [hdiff]
      nlinarith only [mul_pos (sub_pos.mpr hgt) (show 0 < y*(1+x^2) by positivity)]
    have hcompare' (hlt : T^2*y < x) :
        x*(x-y)*(1-x*y) < (f*x-a*y)*(T*R) := by
      rw [hdiff]
      nlinarith only [mul_pos (sub_pos.mpr hlt) (show 0 < y*(1+x^2) by positivity)]
    have hdiff_sign : (U < 0 ∧ 0 < f*x-a*y) ∨ (0 < U ∧ f*x-a*y < 0) := by
      rcases hcase with ⟨ht, hu⟩ | ⟨ht, hu⟩
      · left
        have hmul : x*y*(T^2*y+x)*(T^2*y-x) < 0 := by
          rw [mul_assoc, mul_comm (T^2*y+x), ← mul_assoc, ← hUS]
          exact mul_neg_of_neg_of_pos hu hTR
        have hlt := sub_neg.mp (neg_of_mul_neg_left (by rw [mul_comm]; exact hmul) hxyPlus.le)
        have hyx : y < x := by nlinarith only [mul_pos (sub_pos.mpr ht) hy, hlt]
        exact ⟨hu, pos_of_mul_pos_left (by
          exact (mul_pos (mul_pos hx (sub_pos.mpr hyx)) (sub_pos.mpr hxylt)).trans (hcompare' hlt)) hTR.le⟩
      · right
        have hmul : 0 < x*y*(T^2*y+x)*(T^2*y-x) := by
          rw [mul_assoc, mul_comm (T^2*y+x), ← mul_assoc, ← hUS]
          exact mul_pos hu hTR
        have hgt := sub_pos.mp (pos_of_mul_pos_right hmul hxyPlus.le)
        have hxy' : x < y := by nlinarith only [mul_pos (sub_pos.mpr ht) hy, hgt]
        exact ⟨hu, neg_of_mul_neg_left (by
          exact (hcompare hgt).trans (mul_neg_of_neg_of_pos
            (mul_neg_of_pos_of_neg hx (sub_neg.mpr hxy')) (sub_pos.mpr hxylt))) hTR.le⟩
    apply sub_neg.mp
    rcases hdiff_sign with ⟨hu, hd⟩ | ⟨hu, hd⟩
    · by_contra! h
      have hn := mul_nonpos_of_nonpos_of_nonneg hu.le h
      rw [hdet] at hn
      exact hn.not_gt (by positivity)
    · apply neg_of_mul_neg_left _ hu.le
      rw [mul_comm, hdet]
      exact mul_neg_of_pos_of_neg (by positivity) hd
  · -- F₃ = 0 contradicts the sign forced by U*c = a*f*(1-T²).
    exfalso
    have hthird : (U*x-a*(x^2-y^2))*D = y*F₃ := by
      dsimp [U, D, F₃]
      rw [haR, hfR]
      field_simp [hx1.ne', hy1.ne', hT.ne']
      ring
    have hu : U*x = a*(x^2-y^2) := by
      rw [hF₃, mul_zero] at hthird
      exact sub_eq_zero.mp ((mul_eq_zero.mp hthird).resolve_right hD.ne')
    have hF : h*x*y*(T^2*(1-x^2)-(1-y^2)) = T*(x^2-y^2)*(1-x^2-y^2) :=
      sub_eq_zero.mp hF₃
    rcases hcase with ⟨ht, hUneg⟩ | ⟨ht, hUpos⟩
    · have hsq : x^2-y^2 < 0 := neg_of_mul_neg_left (by rw [mul_comm, ← hu]; exact mul_neg_of_neg_of_pos hUneg hx) ha.le
      have hsub : 0 < T^2*(1-x^2)-(1-y^2) := by
        nlinarith only [mul_pos (sub_pos.mpr ht) hx1, hsq]
      have hleft := mul_pos (mul_pos (mul_pos hhpos hx) hy) hsub
      have hright := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hT hsq) hsum
      linarith only [hF, hleft, hright]
    · have hsq : 0 < x^2-y^2 := pos_of_mul_pos_left (by rw [mul_comm, ← hu]; exact mul_pos hUpos hx) ha.le
      have hsub : T^2*(1-x^2)-(1-y^2) < 0 := by
        nlinarith only [mul_pos (sub_pos.mpr ht) hx1, hsq]
      have hleft := mul_neg_of_pos_of_neg (mul_pos (mul_pos hhpos hx) hy) hsub
      have hright := mul_pos (mul_pos hT hsq) hsum
      linarith only [hF, hleft, hright]

private theorem normalized_no_low_trace {a b c e f p r h : ℝ} {lam : Spec5} {Y : Mat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (hf : 0 < f)
    (hp : 0 < p) (hr : 0 < r) (hh : 0 ≤ h)
    (hY : Y ≠ 0) (hyn : IsSymmNonneg5 Y)
    (hcom : stdH a b c 1 e f p r h * Y = Y * stdH a b c 1 e f p r h)
    (hcomp : ∀ i j, stdH a b c 1 e f p r h i j * Y i j = 0)
    (hs : HasSpectrum5 (stdH a b c 1 e f p r h) lam) (ho : IsOrdered5 lam)
    (ht : p+r+h < lam 2) : False := by
  let q₀ := Y 0 0
  let v₀ := Y 0 1
  let v₁ := Y 1 2
  let k := Y 2 2
  let v₂ := Y 2 3
  let v₃ := Y 3 4
  let q₄ := Y 4 4
  have hform : Y = hCertificate q₀ v₀ v₁ k v₂ v₃ q₄ :=
    certificate_shape ha hb hc zero_lt_one he hf hp hr hyn.1 hcomp
  have E := hEquations_of_commute (hform ▸ hcom)
  obtain ⟨hv₀, hv₁, hv₂, hv₃⟩ := E.path_pos ha hb zero_lt_one he hf hp hr (hyn.2 0 1) (hform ▸ hY)
  let s := v₀⁻¹
  let x := s*v₁
  let T := s*v₃
  let y := (s*v₂)/T
  have hspos : 0 < s := inv_pos.mpr hv₀
  have hx : 0 < x := mul_pos hspos hv₁
  have hT : 0 < T := mul_pos hspos hv₃
  have hy : 0 < y := div_pos (mul_pos hspos hv₂) hT
  have hscale : s • Y = hCertificate (s*q₀) 1 x (s*k) (T*y) T (s*q₄) := by
    have h₀ : s*v₀ = 1 := inv_mul_cancel₀ hv₀.ne'
    have h₂ : T*y = s*v₂ := mul_div_cancel₀ _ hT.ne'
    rw [h₂, hform]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hCertificate, Matrix.smul_apply, smul_eq_mul, x, T, h₀]
  have hcom' : stdH a b c 1 e f p r h * (s • Y) = (s • Y) * stdH a b c 1 e f p r h := by
    rw [Matrix.mul_smul, smul_mul_assoc, hcom]
  have En := hEquations_of_commute (hscale ▸ hcom')
  have hhk : h*(s*k) = 0 := by
    have hz : h * k = 0 := hcomp 2 2
    calc
      _ = s*(h*k) := by ring
      _ = 0 := by rw [hz, mul_zero]
  obtain ⟨hA, hF⟩ := stdH_edge_bounds hp hr hh hs ho ht
  have hsump : 0 < p+r := add_pos hp hr
  have edge_bound {z : ℝ} (hz : 0 < z) (hzz : (p+r+h)*(p+r+h-h) < z^2) : p+r < z := by
    by_contra! hle
    nlinarith only [hzz, mul_nonneg hh hsump.le, mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ p+r+z by positivity)]
  have hax : (p+r)*x < p := by
    nlinarith only [mul_pos (sub_pos.mpr (edge_bound ha hA)) hx, En.e01]
  have hfy : (p+r)*y < r := by
    have hyEq : r = f*y := mul_right_cancel₀ hT.ne' (by linear_combination En.e34)
    nlinarith only [mul_pos (sub_pos.mpr (edge_bound hf hF)) hy, hyEq]
  have hxy : x+y < 1 := by
    by_contra! hn
    nlinarith only [hax, hfy, mul_nonneg hsump.le (sub_nonneg.mpr hn)]
  rcases normalized_certificate_cases En ha hb hc hf hh (mul_nonneg hspos.le (hyn.2 2 2)) hhk hx hy hT hxy with
    ⟨haf, hbe, hpr, hT1, hxy', hq⟩ | ⟨heq, hdet⟩
  · rw [← haf, ← hbe, ← hpr, hT1, ← hxy', ← hq, one_mul] at En
    rw [← haf, ← hbe, ← hpr] at hs
    have hbd := reflection_certificate_bound En ha hb hx (mul_nonneg hspos.le (hyn.2 2 2))
    have hn := reflection_third_lt hc zero_lt_one hp hh hbd hs ho
    linarith
  · have hthird := H_zeroDiagonal_perturbation ha hp hr hf heq hdet hs ho
    linarith only [hthird, ht, hsump]

private theorem smul_stdH (s a b c d e f p r h : ℝ) :
    s • stdH a b c d e f p r h = stdH (s*a) (s*b) (s*c) (s*d) (s*e) (s*f) (s*p) (s*r) (s*h) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stdH, Matrix.smul_apply, smul_eq_mul]

/-- Proposition 4.1. A nonzero nonnegative complementary commuting
certificate forces the third eigenvalue to lie at or below the trace. -/
theorem stdH_excludes_strict_low_trace {a b c d e f p r h : ℝ} {lam : Spec5}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hp : 0 < p) (hr : 0 < r) (hh : 0 ≤ h)
    (hcert : ∃ Y : Mat, Y ≠ 0 ∧ IsSymmNonneg5 Y ∧ stdH a b c d e f p r h * Y = Y * stdH a b c d e f p r h ∧
      ∀ i j, stdH a b c d e f p r h i j * Y i j = 0)
    (hs : HasSpectrum5 (stdH a b c d e f p r h) lam) (ho : IsOrdered5 lam)
    (_htrace : 0 < trace5 lam) : lam 2 ≤ trace5 lam := by
  by_contra! ht
  let s := d⁻¹
  have hspos : 0 < s := inv_pos.mpr hd
  have hsM : s • stdH a b c d e f p r h = stdH (s*a) (s*b) (s*c) 1 (s*e) (s*f) (s*p) (s*r) (s*h) := by
    rw [smul_stdH, show s*d = 1 from inv_mul_cancel₀ hd.ne']
  have hss := hs.smul (stdH_isSymm ..) s
  rw [hsM] at hss
  have hos : IsOrdered5 (s • lam) := by
    refine ⟨mul_le_mul_of_nonneg_left ho.1 hspos.le, mul_le_mul_of_nonneg_left ho.2.1 hspos.le,
      mul_le_mul_of_nonneg_left ho.2.2.1 hspos.le, mul_le_mul_of_nonneg_left ho.2.2.2 hspos.le⟩
  have ht' : s*p+s*r+s*h < (s • lam) 2 := by
    rw [← hs.trace_eq, stdH_trace] at ht
    simpa only [mul_add, Pi.smul_apply, smul_eq_mul] using mul_lt_mul_of_pos_left ht hspos
  obtain ⟨Y, hY, hyn, hcom, hcomp⟩ := hcert
  refine normalized_no_low_trace (mul_pos hspos ha) (mul_pos hspos hb) (mul_pos hspos hc)
    (mul_pos hspos he) (mul_pos hspos hf) (mul_pos hspos hp) (mul_pos hspos hr)
    (mul_nonneg hspos.le hh) hY hyn ?_ ?_ hss hos ht'
  · rw [← hsM, smul_mul_assoc, Matrix.mul_smul, hcom]
  · intro i j
    rw [← hsM, Matrix.smul_apply, smul_eq_mul, mul_assoc, hcomp i j, mul_zero]

/-- In the strict low-trace region a symmetric nonnegative H realization
has a positive orthogonal conjugate, so the spectrum admits a downward shift. -/
theorem zeroPatternH_not_extreme {A : Mat} {lam : Spec5}
    (hA : IsSymmNonneg5 A) (hH : ZeroPatternH A) (hs : HasSpectrum5 A lam)
    (ho : IsOrdered5 lam) (ht : StrictLowTrace lam) : ¬ IsExtremeSpectrum5 lam := by
  obtain ⟨σ, a, b, c, d, e, f, p, r, h, ha, hb, hc, hd, he, hf, hp, hr, hh, hstd⟩ :=
    hH.exists_stdH hA.1
  have hsymm := stdH_isSymm a b c d e f p r h
  have hspec : HasSpectrum5 (stdH a b c d e f p r h) lam := by
    rw [← hstd]
    exact (charpoly_submatrix_equiv A σ).trans hs
  have hpositive : HasPositiveConjugate (stdH a b c d e f p r h) := by
    by_contra hn
    have hnonneg : IsSymmNonneg5 (stdH a b c d e f p r h) := ⟨hsymm, fun i j => by
      rw [← hstd]
      exact hA.2 (σ i) (σ j)⟩
    have hcert := complementary_certificate hnonneg hn
    exact ht.2.not_ge (stdH_excludes_strict_low_trace ha hb hc hd he hf hp hr hh hcert hspec ho ht.1)
  exact hpositive.not_extreme hsymm hspec

end Sniep5
