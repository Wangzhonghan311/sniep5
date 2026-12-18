module
public import Persistent.Odd
public import Persistent.Forward
public import Persistent.Eliminate
public section
namespace Persistent
open Polynomial Matrix Sniep5

set_option maxHeartbeats 1500000 in
theorem read_cycle {U b c d R H p q K J L N : ℝ} {w : Spec}
    (hu : U=c+d-b+1) (hh : H=R*(U-R)) (pq : p+q=1)
    (s : Pentagon (along U b c d R) ![p,0,q,0,0] w)
    (ek : K=U*(U-1)-(c*d-b*(c+d))-H)
    (ej : J=(U-1)*H-U*(c*d-b*(c+d))-b*c*d)
    (el : L=U*(b*c*d)+(c*d-b*(c+d))*H) (en : N=b*c*d*H) :
    let A := w 0^2
    let B := w 1^2
    let C := w 2^2
    let D := w 3^2
    let E := w 4^2
    let P := w 0*w 1*w 2*w 3*w 4
    K=A+B+C+D+E-p*q ∧ J=q*A+p*B+p*C+q*E+D ∧
    L=A*C+B*E+C*E+D*(A+B-p*q) ∧ N=D*(q*A+p*B)+2*P := by
  have poly : spectrumPolynomial (along U b c d R) =
      X^5-Polynomial.C 1*X^4+Polynomial.C (-K)*X^3-Polynomial.C (-J)*X^2+
      Polynomial.C L*X-Polynomial.C N := by
    rw [ek,ej,el,en,hh,hu]
    simp [spectrumPolynomial,along,Fin.prod_univ_succ]
    ring
  have sp : HasSpectrum5 (cycle5 p 0 0 q 0 (w 4) (w 3) (w 2) (w 1) (w 0))
      (along U b c d R) := s.rev0.hs
  have cp := charpoly_cycle5 p q (w 4^2) (w 3^2) (w 2^2) (w 1^2) (w 0^2)
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
  simp only [Real.sqrt_sq (s.hw _).le] at cp
  rw [sp,poly,pq] at cp
  have e0 := congrArg (fun f : ℝ[X] => f.coeff 0) cp
  have e1 := congrArg (fun f : ℝ[X] => f.coeff 1) cp
  have e2 := congrArg (fun f : ℝ[X] => f.coeff 2) cp
  have e3 := congrArg (fun f : ℝ[X] => f.coeff 3) cp
  simp only [coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_C]
    at e0 e1 e2 e3
  norm_num at e0 e1 e2 e3
  dsimp only
  exact ⟨by linarith only [e3],by linarith only [e2],by linarith only [e1],by linarith only [e0]⟩

theorem cycle_data {l w : Spec} {p q : ℝ} (r : Boundary l) (s : Pentagon l ![p,0,q,0,0] w)
    (hp : 0 < p) (hq : 0 ≤ q) (po : q ≤ p) (pq : p+q=1) :
    let A := w 0^2
    let B := w 1^2
    let C := w 2^2
    let D := w 3^2
    let E := w 4^2
    let P := w 0*w 1*w 2*w 3*w 4
    (q=0 ∧ E=A ∧ D=B) ∨ (p=q ∧ A=B ∧ C=E) ∨ ∃ l m η, Remaining p q A B C D E P l m η := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := raw r s hp
  obtain ⟨l,m,η,co⟩ := normalize_comm (s.hw 0) (s.hw 1) (s.hw 2) (s.hw 3) (s.hw 4) h
  have pp := mul_pos (mul_pos (mul_pos (mul_pos (s.hw 0) (s.hw 1)) (s.hw 2)) (s.hw 3)) (s.hw 4)
  have ord := split_cycle ⟨hp,hq,po,pq,sq_pos_of_pos (s.hw 0),sq_pos_of_pos (s.hw 1),
    sq_pos_of_pos (s.hw 2),sq_pos_of_pos (s.hw 3),sq_pos_of_pos (s.hw 4),pp,by simp only [mul_pow]⟩ co
  exact ord.imp_right (Or.imp_right (fun h => ⟨l,m,η,h⟩))

end Persistent
