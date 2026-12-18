module
public import Sniep5.SpectorZeroTrace
public import Sniep5.SecondOrderPositivity
public import Sniep5.McDonaldNeumann
public import Persistent.Defs
@[expose] public section
namespace Sniep5
open Matrix Polynomial
noncomputable section
private theorem spectrum_five (lam : Spec5) : spectrumPolynomial lam =
    (X-C (lam 0))*((X-C (lam 1))*((X-C (lam 2))*((X-C (lam 3))*(X-C (lam 4))))) := by
  simp [spectrumPolynomial, Fin.prod_univ_succ]

open Fiedler in
theorem outer_sufficiency {lam : Spec5} (ho : IsOrdered5 lam) (hp : PerronCondition lam)
    (hm : 0 ≤ lam 0 + lam 2 + lam 3) (ht : 0 ≤ trace5 lam) (hout : lam 2 ≤ trace5 lam) :
    RealizableSpec5 lam := by
  obtain ⟨h01,h12,h23,h34⟩ := ho
  obtain ⟨h0,h04⟩ := hp
  rw [trace5_eq] at ht hout
  by_cases h2 : 0 ≤ lam 2
  · have B := four_roots (lam 0) (lam 1) (lam 3) (lam 4) h01 (h23.trans h12) h34
      (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith)
    apply (append B h2 (h12.trans h01)).realizes
    simp only [factors_cons,factors_nil,mul_one,spectrum_five]; ring
  by_cases h1 : lam 1 ≤ 0
  · apply (one_positive (lam 0) [lam 1,lam 2,lam 3,lam 4]
      (by simpa using And.intro h1 ⟨by linarith,by linarith,by linarith⟩)
      (by simp; linarith)).realizes
    simp [factors,spectrumPolynomial,Fin.prod_univ_succ]
  let a := max (lam 1) (-lam 2-lam 3)
  let b := lam 0+lam 1-a
  have ha : a ≤ lam 0 := max_le h01 (by linarith)
  have aq : lam 1 ≤ a := le_max_left ..
  have atail : -lam 2-lam 3 ≤ a := le_max_right ..
  have btail : 0 ≤ b+lam 4 := by
    dsimp [b,a]; rcases le_total (lam 1) (-lam 2-lam 3) with h|h <;> simp [h] <;> linarith
  let A := one_positive a [lam 2,lam 3] (by simp; constructor <;> linarith) (by simp; linarith)
  let B := one_positive b [lam 4] (by simpa using (show lam 4 ≤ 0 by linarith)) (by simpa using btail)
  apply (couple A B (p := lam 0) aq ha (by dsimp [b]; linarith) (by dsimp [b]; linarith)
    (by dsimp [b]; ring)).realizes
  simp only [factors_cons,factors_nil,mul_one,spectrum_five]; ring

end
end Sniep5
