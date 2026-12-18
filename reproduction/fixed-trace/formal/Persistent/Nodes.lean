module
public import Persistent.DetFactors
import Mathlib.LinearAlgebra.Vandermonde
public section
namespace Persistent.Centered
open Polynomial Matrix
noncomputable section
variable {R : Type*} [CommRing R]
-- Adapted from the coefficient and Vandermonde lemmas in ProjectionBound (a44fc8d).
private def sylColumn (P Q : R[X]) (s : Fin 10) : R[X] :=
  Fin.addCases (m := 6) (n := 4) (fun i => Q*X^(i:ℕ)) (fun i => P*X^(i:ℕ)) s

private theorem sylColumn_coeff {P Q : R[X]} (hp : P.natDegree ≤ 6) (hq : Q.natDegree ≤ 4)
    (i s : Fin 10) : (sylvester P Q 6 4) i s = (sylColumn P Q s).coeff i := by
  induction s using @Fin.addCases 6 4 <;>
    simp only [sylvester,Matrix.of_apply,sylColumn,Fin.addCases_left,Fin.addCases_right,coeff_mul_X_pow',
      Set.mem_Icc] <;> split_ifs <;> first | rfl | omega | (symm;apply coeff_eq_zero_of_natDegree_lt; omega)

private theorem sylColumn_degree {P Q : R[X]} (hp : P.natDegree ≤ 6) (hq : Q.natDegree ≤ 4)
    (s : Fin 10) : (sylColumn P Q s).natDegree < 10 := by
  induction s using @Fin.addCases 6 4 with
  | left i =>
    simpa only [sylColumn,Fin.addCases_left] using
      ((natDegree_mul_le_of_le hq (natDegree_X_pow_le i)).trans_lt (by omega : 4+i.val < 10))
  | right i =>
    simpa only [sylColumn,Fin.addCases_right] using
      ((natDegree_mul_le_of_le hp (natDegree_X_pow_le i)).trans_lt (by omega : 6+i.val < 10))

private theorem evaluation_columns {k : ℕ} (hk : k ≤ 7) (z : Fin k → ℝ)
    (inj : Function.Injective z) (nz : ∀ j, z j ≠ 0) :
    let n := 10-k
    let e : Fin n ⊕ Fin k ≃ Fin 10 := finSumFinEquiv.trans (finCongr (by dsimp [n]; omega))
    let T : Matrix (Fin 10) (Fin 10) ℝ[X] := fun i j => (e.symm j).elim
      (fun l => (1 : Matrix (Fin 10) (Fin 10) ℝ[X]) i (e (.inl l)))
      (fun r => C (z r)^(i:ℕ))
    IsUnit T.det := by
  dsimp only
  let n := 10-k
  let e : Fin n ⊕ Fin k ≃ Fin 10 := finSumFinEquiv.trans (finCongr (by dsimp [n]; omega))
  let T : Matrix (Fin 10) (Fin 10) ℝ[X] := fun i j => (e.symm j).elim
    (fun l => (1 : Matrix (Fin 10) (Fin 10) ℝ[X]) i (e (.inl l)))
    (fun r => C (z r)^(i:ℕ))
  change IsUnit T.det
  let U : Matrix (Fin n) (Fin k) ℝ[X] := fun i j => T (e (.inl i)) (e (.inr j))
  let V : Matrix (Fin k) (Fin k) ℝ := (vandermonde z)ᵀ * diagonal (fun j => (z j)^n)
  have eq : T.submatrix e e = fromBlocks 1 U 0 ((C : ℝ →+* ℝ[X]).mapMatrix V) := by
    apply Matrix.ext
    rintro (i|i) (j|j)
    · change T (e (.inl i)) (e (.inl j)) = (1 : Matrix (Fin n) (Fin n) ℝ[X]) i j
      simp [T,Matrix.one_apply]
    · rfl
    · change T (e (.inr i)) (e (.inl j)) = 0
      simp [T,Matrix.one_apply]
    · change T (e (.inr i)) (e (.inr j)) = C (V i j)
      simp only [T,e.symm_apply_apply,Sum.elim_inr,V,Matrix.mul_diagonal,
        Matrix.transpose_apply,vandermonde_apply,map_mul,map_pow]
      have ei : (e (.inr i)).val = n+i.val := rfl
      rw [ei,pow_add,mul_comm]
  have nv : V.det ≠ 0 := by
    simp only [V,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal]
    exact mul_ne_zero (det_vandermonde_ne_zero_iff.mpr inj) (Finset.prod_ne_zero_iff.mpr
      (fun i _ => pow_ne_zero _ (nz i)))
  rw [← Matrix.det_submatrix_equiv_self e T,eq,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,
    one_mul,← RingHom.map_det]
  exact nv.isUnit.map C


theorem simultaneous_nodes {k : ℕ} (hk : k ≤ 7) (z : Fin k → ℝ)
    (inj : Function.Injective z) (nz : ∀ j, z j ≠ 0) (w p L : ℝ[X]) (np : p ≠ 0)
    (P Q : ℝ[X][X]) (dh : P.natDegree ≤ 6) (dk : Q.natDegree ≤ 4)
    (lo : Low P Q p L)
    (hpw : ∀ j, w ∣ P.eval (C (z j))) (hqw : ∀ j, w ∣ Q.eval (C (z j))) :
    p^2*L*w^k ∣ resultant P Q 6 4 := by
  classical
  let n := 10-k
  let e : Fin n ⊕ Fin k ≃ Fin 10 := finSumFinEquiv.trans (finCongr (by dsimp [n]; omega))
  let T : Matrix (Fin 10) (Fin 10) ℝ[X] := fun i j => (e.symm j).elim
    (fun l => (1 : Matrix (Fin 10) (Fin 10) ℝ[X]) i (e (.inl l)))
    (fun r => C (z r)^(i:ℕ))
  have ht : IsUnit T.det := evaluation_columns hk z inj nz
  let M := syl P Q
  let row (i : Fin 10) := sylColumn P Q i
  have hdvd (i : Fin 10) (r : Fin k) : w ∣ (row i).eval (C (z r)) := by
    dsimp only [row]
    induction i using @Fin.addCases 6 4 <;>
      simp only [sylColumn,Fin.addCases_left,Fin.addCases_right,eval_mul] <;>
      first | exact dvd_mul_of_dvd_left (hpw r) _ | exact dvd_mul_of_dvd_left (hqw r) _
  have left (i : Fin 10) (l : Fin n) : (M*T) i (e (.inl l)) = M i (e (.inl l)) := by
    rw [Matrix.mul_apply]
    simpa only [T,e.symm_apply_apply,Sum.elim_inl] using
      (show ∑ c, M i c * (1 : Matrix (Fin 10) (Fin 10) ℝ[X]) c (e (.inl l)) = _ by
        simp only [← Matrix.mul_apply,Matrix.mul_one])
  have right (i : Fin 10) (r : Fin k) : (M*T) i (e (.inr r)) =
      (row i).eval (C (z r)) := by
    rw [Matrix.mul_apply]
    simp only [T,e.symm_apply_apply,Sum.elim_inr,M,syl,transpose_apply,sylColumn_coeff dh dk]
    rw [Fin.sum_univ_eq_sum_range (fun j => (row i).coeff j*C (z r)^j),
      eval_eq_sum_range' (sylColumn_degree dh dk i)]
  let g (j : Fin 10) : ℝ[X] := (e.symm j).elim (fun _ => 1) (fun _ => w)
  have prod : ∏ i,g i = w^k := by rw [← e.prod_comp]; simp [g,Fintype.prod_sum_type]
  rw [resultant,← det_transpose]
  apply ht.dvd_mul_right.mp
  change _ ∣ M.det*T.det
  rw [← Matrix.det_mul]
  apply scaled_dvd (M*T) (lowRow p) (fun j => lowCol p L j*g j)
  · simp [lowRow,np]
  · rw [Finset.prod_mul_distrib,prod]
    simp [Fin.prod_univ_succ,lowRow,lowCol]; ring
  · intro i j
    obtain ⟨l|r,rfl⟩ := e.surjective j
    · rw [left,show g (e (.inl l))=1 by simp [g],mul_one]
      exact low_entries lo i _
    · have ei : (e (.inr r)).val = n+r.val := rfl
      have n0 : e (.inr r) ≠ 0 := by intro h; rw [h] at ei; simp [n] at ei; omega
      have n1 : e (.inr r) ≠ 1 := by intro h; rw [h] at ei; simp [n] at ei; omega
      rw [right,show g (e (.inr r))=w by simp [g],
        show lowCol p L (e (.inr r))=1 by simp [lowCol,n0,n1],one_mul]
      exact dvd_mul_of_dvd_right (hdvd i r) _

end
end Persistent.Centered
