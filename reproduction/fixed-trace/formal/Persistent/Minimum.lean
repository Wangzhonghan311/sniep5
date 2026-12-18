module
public import Sniep5.SecondOrderPositivity
public import Persistent.Defs
import Mathlib.Topology.Instances.Matrix

@[expose] public section
namespace Persistent
open Sniep5 Matrix Set
open scoped Matrix
local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ

theorem bridge (l : Spec) : Realizable l ↔ RealizableSpec5 l := by
  constructor
  · rintro ⟨M,h,n,s⟩
    exact ⟨M,⟨h,n⟩,s⟩
  · rintro ⟨M,⟨h,n⟩,s⟩
    exact ⟨M,h,n,s⟩

noncomputable def along (U b c d R : ℝ) : Spec := ![R,U-R,b,-c,-d]

theorem compact_line (U b c d r : ℝ) :
    IsCompact {R | R ∈ Icc d r ∧ Realizable (along U b c d R)} := by
  let F (p : ℝ × Mat) := p.2ᵀ * diagonal (along U b c d p.1) * p.2
  let S := (Icc d r ×ˢ {Q : Mat | Qᵀ * Q = 1}) ∩ {p | ∀ i j, 0 ≤ F p i j}
  have hf : Continuous F := by
    have hd : Continuous (fun p : ℝ × Mat => along U b c d p.1) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [along] <;> fun_prop
    exact continuous_snd.matrix_transpose.matrix_mul hd.matrix_diagonal |>.matrix_mul continuous_snd
  have hc : IsCompact S := (isCompact_Icc.prod compact_orthogonal).inter_right
    (isClosed_nonnegative.preimage hf)
  convert hc.image continuous_fst using 1
  ext R
  constructor
  · rintro ⟨hr,h⟩
    obtain ⟨M,hm,hs⟩ := (bridge _).mp h
    obtain ⟨Q,hQ,eq⟩ := hs.orthogonal_diagonalization hm.1
    refine ⟨(R,Q),⟨⟨hr,hQ⟩,?_⟩,rfl⟩
    change ∀ i j, 0 ≤ (Qᵀ * diagonal (along U b c d R) * Q) i j
    rw [← eq]
    exact hm.2
  · rintro ⟨⟨R,Q⟩,⟨⟨hR,hQ⟩,hp⟩,rfl⟩
    exact ⟨hR,_,symm_conjugate (isSymm_diagonal _) Q,hp,
      (charpoly_orthogonal_conj _ _ hQ).trans (charpoly_diagonal _)⟩

theorem minimum_certificate (U b c d r : ℝ) (hd : d ≤ r) (hu : U < 2*d)
    (hb : b ≤ U-r) (hc : -c ≤ b) (hcd : c ≤ d) (hr : Realizable (along U b c d r)) :
    ∃ R ∈ Icc d r, Realizable (along U b c d R) ∧
      (∀ T ∈ Icc d r, Realizable (along U b c d T) → R ≤ T) ∧
      ∀ M : Mat, IsSymmNonneg5 M → HasSpectrum5 M (along U b c d R) →
        ¬ HasPositiveConjugate M ∧
        ∃ Y : Mat, Y ≠ 0 ∧ IsSymmNonneg5 Y ∧ M * Y = Y * M ∧ ∀ i j, M i j * Y i j = 0 := by
  obtain ⟨R,⟨⟨h1,h2⟩,h3⟩,hmin⟩ := (compact_line U b c d r).exists_isMinOn
    ⟨r,⟨hd,le_rfl⟩,hr⟩ continuous_id.continuousOn
  have least : ∀ T ∈ Icc d r, Realizable (along U b c d T) → R ≤ T :=
    fun _ ht h => hmin ⟨ht,h⟩
  refine ⟨R,⟨h1,h2⟩,h3,least,?_⟩
  intro M hm hs
  suffices hn : ¬ HasPositiveConjugate M from ⟨hn,complementary_certificate hm hn⟩
  intro hp
  obtain ⟨P,hP,hpP,he⟩ := hp.exists_isospectral hm.1
  obtain ⟨δ,hδ,hi⟩ := strictly_positive_interior hP hpP
    (show HasSpectrum5 P (along U b c d R) from he.trans hs)
  let ε := min (δ/2) ((2*d-U)/4)
  have he0 : 0 < ε := lt_min (by linarith) (by linarith)
  have he1 : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have he2 : ε ≤ (2*d-U)/4 := min_le_right _ _
  have ht : RealizableSpec5 (along U b c d (R-ε)) := by
    apply hi
    intro i
    fin_cases i <;> simp [along,abs_lt] <;> (first | assumption | constructor <;> linarith)
  have ho : IsOrdered5 (along U b c d (R-ε)) := by
    simp only [IsOrdered5,along,Matrix.cons_val_zero]
    norm_num
    repeat' first | constructor | linarith
  have per := (ht.perron ho).2
  simp [along] at per
  have := least (R-ε) ⟨per,by linarith⟩ ((bridge _).mpr ht)
  linarith
end Persistent
