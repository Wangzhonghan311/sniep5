module
public import Persistent.Weighted
@[expose] public section
namespace Persistent.Weighted
open Polynomial
noncomputable section
local notation "π₀" => (evalRingHom (0:ℝ))

theorem at_linear {P : ℝ[X]} {r : ℝ} (hp : P.eval r ≠ 0) : IsCoprime (X-C r) P := by
  obtain ⟨D,e⟩ := X_sub_C_dvd_sub_C_eval (p:=P) (a:=r)
  refine ⟨-D*C (P.eval r)⁻¹,C (P.eval r)⁻¹,?_⟩
  have he : C (P.eval r)⁻¹*C (P.eval r)=1 := by rw [← map_mul, inv_mul_cancel₀ hp,map_one]
  linear_combination he+C (P.eval r)⁻¹*e

theorem zero2 {P : ℝ[X]} (h0 : P.eval 0=0) (h1 : P.derivative.eval 0=0) :
    X^2 ∣ P := by
  obtain ⟨A,e⟩ := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero] : P.coeff 0=0)
  rw [e,derivative_mul] at h1
  simp at h1
  rw [e,sq]
  exact mul_dvd_mul_left _ (X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero]))

theorem lift4 (P : ℝ[X][X]) (a : ℝ[X]) (ha : a.eval 0=1)
    (he : X^2 ∣ P.eval a) (hd : ((P.map π₀).derivative.eval 1) ≠ 0) :
    ∃ b : ℝ[X], b.eval 0=1 ∧ b.derivative.eval 0=a.derivative.eval 0 ∧ X^4 ∣ P.eval b := by
  obtain ⟨A,hA⟩ := X_sub_C_dvd_sub_C_eval (p:=P) (a:=a)
  have ev : (A.eval a).eval 0 ≠ 0 := by
    have eq := congrArg derivative hA
    simp only [map_sub,derivative_C,derivative_mul,derivative_X,sub_zero,one_mul] at eq
    rw [derivative_map,← ha] at hd
    change eval (π₀ a) _ ≠ 0 at hd
    rw [eval_map_apply,eq] at hd
    simpa using hd
  have co : IsCoprime (X^2) (A.eval a) := by
    have hc := at_linear ev
    simp only [map_zero,sub_zero] at hc
    exact hc.pow_left
  obtain ⟨u,v,h⟩ := co
  obtain ⟨r,hr⟩ := he
  let b := a-X^2*v*r
  refine ⟨b,by simp [b,ha],by simp [b,derivative_mul,derivative_pow],?_⟩
  obtain ⟨w,hw⟩ := sub_dvd_eval_sub b a A
  have h' := congrArg (eval b) hA
  simp only [eval_sub,eval_C,eval_mul,eval_X] at h'
  rw [sub_eq_iff_eq_add.mp h',sub_eq_iff_eq_add.mp hw,hr]
  refine ⟨v^2*r^2*w+u*r,?_⟩
  unfold b
  linear_combination -(X^2*r)*h

theorem res_congruence (P Q Q' : ℝ[X][X]) {v : ℝ[X]} (he : C v ∣ Q-Q') :
    v ∣ resultant P Q 7 4-resultant P Q' 7 4 := by
  let I := Ideal.span {v}
  let φ := Ideal.Quotient.mk I
  have hv : φ v=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have eq : Q.map φ=Q'.map φ := by
    obtain ⟨A,e⟩ := he
    apply sub_eq_zero.mp
    rw [← Polynomial.map_sub,e,Polynomial.map_mul,Polynomial.map_C,hv,map_zero,zero_mul]
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq (I:=I)).mp
  change φ _=φ _
  rw [← resultant_map_map,← resultant_map_map,eq]

theorem res_lift {P Q : ℝ[X][X]} (dp : P.natDegree ≤ 7) (dq : Q.natDegree ≤ 4)
    {a : ℝ[X]} (ha : a.eval 0=1) (hq : X^4 ∣ Q.eval a)
    {f g : ℝ[X]} (ep : P.map π₀=f) (eq : Q.map π₀=(X-C 1)*g)
    (dg : g.natDegree=3) (nz : resultant f g 7 3 ≠ 0)
    {r : ℝ[X]} (hr : P.eval a=X^3*r) (nr : r.eval 0 ≠ 0) :
    ∃ u : ℝ[X], resultant P Q 7 4=X^3*u ∧ u.eval 0 ≠ 0 := by
  obtain ⟨A,hA⟩ := X_sub_C_dvd_sub_C_eval (p:=Q) (a:=a)
  have eA : A.map π₀=g := by
    have h0 : (Q.eval a).eval 0=0 := by obtain ⟨q,e⟩ := hq; simp [e]
    have hm := congrArg (Polynomial.map π₀) hA
    rw [Polynomial.map_sub,eq,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_C] at hm
    simp only [coe_evalRingHom,h0,ha,map_zero,sub_zero] at hm
    exact mul_left_cancel₀ (X_sub_C_ne_zero 1) hm.symm
  have da : A.natDegree=3 := by
    have lo : 3 ≤ A.natDegree := by rw [← dg,← eA]; exact natDegree_map_le
    have ne : A ≠ 0 := by intro e; simp [e] at lo
    have hi : ((X-C a)*A).natDegree ≤ 4 := by
      rw [← hA]
      exact (natDegree_sub_le _ _).trans (max_le dq (by simp))
    rw [natDegree_mul (X_sub_C_ne_zero a) ne,natDegree_X_sub_C] at hi
    omega
  have nz' : (resultant P A 7 3).eval 0 ≠ 0 := by
    change π₀ _ ≠ 0
    rwa [← resultant_map_map,ep,eA]
  have dv : C (X^4) ∣ Q-(X-C a)*A := by
    rw [← hA,sub_sub_cancel]
    obtain ⟨v,e⟩ := hq
    exact ⟨C v,by rw [e,map_mul]⟩
  have identity := resultant_mul_right P (X-C a) A 7 dp
  rw [natDegree_X_sub_C,da,resultant_X_sub_C_right _ _ _ dp] at identity
  obtain ⟨w,hw⟩ := res_congruence P Q _ dv
  rw [show 4=1+3 by rfl] at hw
  rw [identity,hr] at hw
  exact ⟨X*w-r*resultant P A 7 3,by linear_combination hw,by simp [nr,nz']⟩

end
end Persistent.Weighted
