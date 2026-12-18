module
public import Persistent.Energy
public import Persistent.Minimum
import Mathlib.Topology.Instances.Matrix
@[expose] public section
namespace Persistent
open Matrix Sniep5 Set Filter
open scoped Topology
local notation "Mat" => Matrix (Fin 5) (Fin 5) ℝ

theorem eigen_top_commute {M Y Q : Mat} {lam : Spec5} (hQ : Qᵀ*Q=1)
    (hM : M=Qᵀ*diagonal lam*Q) (ho : IsOrdered5 lam) (hg : lam 1 < lam 0)
    (co : M*Y=Y*M) : ∃ α : ℝ, Y *ᵥ rowVec Q 0 = α • rowVec Q 0 := by
  let v := Y *ᵥ rowVec Q 0
  have hv : M *ᵥ v=lam 0 • v := by
    unfold v rowVec
    rw [mulVec_mulVec,co,← mulVec_mulVec,eigenvector_of_diagonalization hQ hM,mulVec_smul]
  have he : diagonal lam *ᵥ (Q *ᵥ v)=lam 0 • (Q *ᵥ v) := by
    rw [← mulVec_smul,← hv]
    conv => rhs; rw [mulVec_mulVec]
    rw [show Q*M=diagonal lam*Q by rw [hM,← mul_assoc,← mul_assoc,mul_eq_one_comm.mp hQ,one_mul],
      ← mulVec_mulVec]
  have hh : Q *ᵥ v = (Q *ᵥ v) 0 • (Pi.single 0 1 : Spec5) := by
    ext i
    by_cases hi : i=0
    · simp [hi]
    have hi' : lam i < lam 0 := (antitone_of_ordered ho (show 1 ≤ i by omega)).trans_lt hg
    have eq := congrFun he i
    simp only [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at eq
    simp [hi,show (Q *ᵥ v) i = 0 from
      (mul_eq_zero.mp (show (lam i-lam 0)*(Q *ᵥ v) i=0 by linarith)).resolve_left
        (sub_ne_zero.mpr hi'.ne)]
  refine ⟨(Q *ᵥ v) 0,?_⟩
  have q := congrArg (fun x => Qᵀ *ᵥ x) hh
  simp only [mulVec_mulVec,hQ,one_mulVec,mulVec_smul] at q
  exact q

noncomputable def dir : Spec5 := ![1,-1,0,0,0]
theorem trace_direction (Y Q : Mat) :
    (Y*(Qᵀ*diagonal dir*Q)).trace =
      rowVec Q 0 ⬝ᵥ (Y *ᵥ rowVec Q 0) - rowVec Q 1 ⬝ᵥ (Y *ᵥ rowVec Q 1) := by
  have eq (i : Fin 5) : (Q*Y*Qᵀ) i i = rowVec Q i ⬝ᵥ (Y *ᵥ rowVec Q i) := by
    rw [mul_assoc]
    simp [rowVec, Matrix.mul_apply, dotProduct,Matrix.mulVec,Pi.single_apply]
  rw [← mul_assoc Y,trace_mul_comm,← mul_assoc,← mul_assoc]
  simp [trace,Fin.sum_univ_five,dir,eq,sub_eq_add_neg]

theorem strict_direction {M Y Q : Mat} {lam : Spec5} (hm : IsSymmNonneg5 M)
    (sp : HasSpectrum5 M lam) (ho : IsOrdered5 lam) (hl : StrictLowTrace lam)
    (hQ : Qᵀ*Q=1) (hM : M=Qᵀ*diagonal lam*Q) (hne : Y ≠ 0)
    (hy : IsSymmNonneg5 Y) (co : M*Y=Y*M) (hd : ∀ i j, M i j*Y i j=0) :
    0 < (Y*(Qᵀ*diagonal dir*Q)).trace := by
  have hp := RealizableSpec5.perron ⟨M,hm,sp⟩ ho
  have hg : lam 1 < lam 0 := by
    have h := hl.2
    rw [trace5_eq] at h
    linarith [hp.2,ho.2.2.2]
  obtain ⟨α,he⟩ := eigen_top_commute hQ hM ho hg co
  obtain ⟨p,hp,hs⟩ := perron_sign hm sp ho hl hQ hM
  have porth : rowVec Q 1 ⬝ᵥ p = 0 := by
    rcases hs with rfl|rfl <;> simp [rowDot hQ]
  have ep : Y *ᵥ p=α • p := by
    rcases hs with rfl|rfl <;> simp [mulVec_neg,he]
  have ec := LoewyMcDonald.certificate_cycle hm sp ho hl hne hy co hd
  have hs' := energy_strict hy hp (show rowVec Q 1 ⬝ᵥ rowVec Q 1=1 by simp [rowDot hQ])
    porth ep ec
  simpa [trace_direction,he,dotProduct_smul,rowDot hQ] using sub_pos.mpr hs'

theorem local_rise (lam : Spec5) (ho : IsOrdered5 lam) (hl : StrictLowTrace lam)
    (hr : Realizable lam) : ∀ᶠ t in 𝓝[>] (0:ℝ), Realizable (lam+t • dir) := by
  obtain ⟨M,hm,sp⟩ := (bridge _).mp hr
  obtain ⟨Q,hQ,hM⟩ := sp.orthogonal_diagonalization hm.1
  let N := Qᵀ*diagonal dir*Q
  have hn : N.IsSymm := symm_conjugate (isSymm_diagonal _) _
  filter_upwards [affine_rise hm hn (fun _ => strict_direction hm sp ho hl hQ hM)] with t hp
  obtain ⟨A,ha,hp',hc⟩ := hp.exists_isospectral (hm.1.add (hn.smul _))
  refine ⟨A,ha,fun i j => (hp' i j).le,hc.trans ?_⟩
  rw [show M+t • N=Qᵀ*diagonal (lam+t • dir)*Q by
    rw [show diagonal (lam+t • dir) = diagonal lam+t • diagonal dir by ext i j; by_cases h : i=j <;> simp [h],mul_add,add_mul,Matrix.mul_smul,smul_mul_assoc,← hM],
    charpoly_orthogonal_conj _ _ hQ,charpoly_diagonal]

theorem lift (U b c d r R : ℝ) (hu : U < 2*d) (hb : b ≤ U-r) (hc : -c ≤ b)
    (hcd : c ≤ d) (hT : 0 < U+b-c-d) (hB : U+b-c-d < b)
    (hR : R ∈ Icc d r) (hr : Realizable (along U b c d R)) :
    Realizable (along U b c d r) := by
  obtain ⟨x,⟨⟨hx,hxr⟩,hreal⟩,hmax⟩ := (compact_line U b c d r).exists_isMaxOn
    ⟨R,hR,hr⟩ continuous_id.continuousOn
  rcases hxr.eq_or_lt with he|he
  · rwa [← he]
  have ho : IsOrdered5 (along U b c d x) := by
    simp [IsOrdered5,along]
    repeat' first | constructor | linarith
  have hl : StrictLowTrace (along U b c d x) := by
    simp [StrictLowTrace,trace5_eq,along]
    repeat' first | constructor | linarith
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have ub : ∀ᶠ t in 𝓝[>] (0:ℝ), t < r-x := nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.mpr he))
  obtain ⟨t,⟨ht,hu'⟩,h⟩ := ((pos.and ub).and (local_rise _ ho hl hreal)).exists
  rw [show along U b c d x+t • dir=along U b c d (x+t) by
    ext i; fin_cases i <;> simp [along,dir]; ring] at h
  have bad : x+t ≤ x := hmax (show x+t ∈ {y | y ∈ Icc d r ∧ Realizable (along U b c d y)}
    from ⟨⟨by linarith,by linarith⟩,h⟩)
  linarith
end Persistent
