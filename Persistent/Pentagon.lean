module
public import Persistent.Cycle
public import Persistent.Minimum
public import Sniep5.BranchCSufficiency
@[expose] public section
namespace Sniep5
open Matrix
local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ
-- Cycle coordinates and permutations from CycleNecessityQ0 at a44fc8d.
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

theorem stdCycle5_isSymm (d a : Spec5) : (stdCycle5 d a).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem stdCycle5_nonneg {d a : Spec5} (hd : ∀ i, 0 ≤ d i) (ha : ∀ i, 0 < a i) :
    IsSymmNonneg5 (stdCycle5 d a) := by
  refine ⟨stdCycle5_isSymm .., ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact hd _ | exact (ha _).le | exact le_rfl

theorem cycle5_certificate_chords {d a : Spec5} {Y : Mat} (ha : ∀ i, 0 < a i)
    (hy : Y.IsSymm) (hc : ∀ i j, stdCycle5 d a i j * Y i j = 0) :
    Y = chordCycle5 (fun i => Y i i) (fun i => Y (i-1) (i+1)) := by
  have hz (i j : Fin 5) (hn : stdCycle5 d a i j ≠ 0) : Y i j = 0 :=
    (mul_eq_zero.mp (hc i j)).resolve_left hn
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact hy.apply _ _ | exact hz _ _ (ha _).ne'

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

end Sniep5
namespace Persistent
open Matrix Sniep5 Sniep5.LoewyMcDonald
local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ

structure Boundary (l : Spec) : Prop where
  ho : IsOrdered5 l
  hl : StrictLowTrace l
  real : Realizable l
  blocked : ∀ M : Mat, IsSymmNonneg5 M → HasSpectrum5 M l → ¬ HasPositiveConjugate M

structure Pentagon (l d w : Spec) : Prop where
  hd : ∀ i, 0 ≤ d i
  hw : ∀ i, 0 < w i
  hs : HasSpectrum5 (stdCycle5 d w) l

variable {l d w : Spec}
theorem Pentagon.nn (h : Pentagon l d w) : IsSymmNonneg5 (stdCycle5 d w) :=
  stdCycle5_nonneg h.hd h.hw
theorem Pentagon.rot (h : Pentagon l d w) (i : Fin 5) :
    Pentagon l (d ∘ rotation5 i) (w ∘ rotation5 i) := by
  refine ⟨fun _ => h.hd _,fun _ => h.hw _,?_⟩
  rw [← stdCycle5_rotate]
  exact (charpoly_submatrix_equiv _ _).trans h.hs

theorem two_off {M : Mat} {e : Equiv.Perm (Fin 5)} (hm : M.IsSymm)
    (he : ∀ i, 0 < M (e i) (e (i+1))) (i j : Fin 5) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ 0 < M i k := by
  obtain ⟨x,rfl⟩ := e.surjective i
  have h : ∀ t : Fin 5, t+1 ≠ t ∧ t-1 ≠ t ∧ t-1 ≠ t+1 := by decide
  by_cases eq : e (x+1)=j
  · refine ⟨e (x-1),e.injective.ne (h x).2.1,eq ▸ e.injective.ne (h x).2.2,?_⟩
    rw [hm.apply]; simpa using he (x-1)
  · exact ⟨_,e.injective.ne (h x).1,eq,he x⟩

theorem Boundary.off (b : Boundary l) {M : Mat} (hn : IsSymmNonneg5 M)
    (hs : HasSpectrum5 M l) (i j : Fin 5) : ∃ k, k ≠ i ∧ k ≠ j ∧ 0 < M i k := by
  obtain ⟨σ,hσ⟩ := positive_five_cycle hn hs b.ho (hs.trace_eq ▸ b.hl.2)
  let f : Equiv.Perm (Fin 5) :=
    ⟨![0,2,4,1,3],![0,3,1,4,2],by decide,by decide⟩
  apply two_off (e:=f.trans σ) hn.1 _ i j
  intro x
  change 0 < M (σ (f x)) (σ (f (x+1)))
  rw [show f (x+1)=f x+2 by fin_cases x <;> rfl]
  exact hσ _

theorem Boundary.pentagon (b : Boundary l) : ∃ d w, Pentagon l d w := by
  obtain ⟨M,hm,hs⟩ := (bridge _).mp b.real
  obtain ⟨Y,hn,hy,hc,hp⟩ := complementary_certificate hm (b.blocked _ hm hs)
  obtain ⟨e,h⟩ := certificate_cycle hm hs b.ho b.hl hn hy hc hp
  let f : Equiv.Perm (Fin 5) :=
    ⟨![0,2,4,1,3],![0,3,1,4,2],by decide,by decide⟩
  let σ := f.trans e
  let A := M.submatrix σ σ
  have ha : IsSymmNonneg5 A := ⟨hm.1.submatrix _,fun _ _ => hm.2 _ _⟩
  have sp : HasSpectrum5 A l := (charpoly_submatrix_equiv _ _).trans hs
  have hz (i : Fin 5) : A i (i+2) = 0 := by
    apply (mul_eq_zero.mp (hp (σ i) (σ (i+2)))).resolve_right
    change Y (e (f i)) (e (f (i+2))) ≠ 0
    rw [show f i=f (i+2)+1 by fin_cases i <;> rfl]
    rw [hy.1.apply]; exact (h _).ne'
  have hw (i : Fin 5) : 0 < A i (i+1) := by
    obtain ⟨k,hk,hk',hk0⟩ := b.off ha sp i (i-1)
    have h5 : ∀ i k : Fin 5, k ≠ i → k ≠ i-1 → k=i+1 ∨ k=i+2 ∨ i=k+2 := by decide
    rcases h5 i k hk hk' with rfl|rfl|hi
    · exact hk0
    · exact (hk0.ne' (hz _)).elim
    · rw [hi,ha.1.apply,hz] at hk0; exact (lt_irrefl _ hk0).elim
  refine ⟨fun i => A i i, fun i => A i (i+1),fun i => ha.2 _ _,hw,?_⟩
  have he : stdCycle5 (fun i => A i i) (fun i => A i (i+1)) = A := by
    ext i j
    have rev (k : Fin 5) : 0 = A (k+2) k := (hz k).symm.trans (ha.1.apply _ _).symm
    fin_cases i <;> fin_cases j <;> first | rfl | exact ha.1.apply _ _ | exact (hz _).symm | exact rev 0 | exact rev 1 | exact rev 2 | exact rev 3 | exact rev 4
  rwa [he]

theorem chord_pos (b : Boundary l) (s : Pentagon l d w) {Y : Mat} (hn : Y ≠ 0)
    (hy : IsSymmNonneg5 Y) (hc : stdCycle5 d w * Y=Y * stdCycle5 d w)
    (hp : ∀ i j, stdCycle5 d w i j * Y i j=0) (i : Fin 5) : 0 < Y i (i+2) := by
  obtain ⟨e,h⟩ := certificate_cycle s.nn s.hs b.ho b.hl hn hy hc hp
  obtain ⟨k,hk,hk',hk0⟩ := two_off hy.1 h i (i-2)
  have h5 : ∀ i k : Fin 5, k ≠ i → k ≠ i-2 → k=i+2 ∨ k=i+1 ∨ i=k+1 := by decide
  have edge (j : Fin 5) : 0 < stdCycle5 d w j (j+1) := by fin_cases j <;> exact s.hw _
  have hz := (mul_eq_zero.mp (hp i k)).resolve_right hk0.ne'
  rcases h5 i k hk hk' with rfl|rfl|hi
  · exact hk0
  · exact ((edge _).ne' hz).elim
  · rw [hi,s.nn.1.apply] at hz; exact ((edge _).ne' hz).elim
end Persistent
