module
public import Persistent.Defs
@[expose] public section
namespace Persistent

structure Chart (K J L N z n D u k t : ℝ) : Prop where
  hn : 0 < n
  hn' : 4*n ≤ 1
  hd : 0 < D
  hu : 1 < 2*u
  hk : 0 < k
  ht : 0 ≤ t
  ht' : t < 1
  eu : u = 1-t+2*n*t^2
  ed : (2*u-1)*D=z^2-z+n
  ek : k*(1-t+n*t^2)=u*D
  eK : K=2*z^2-z+3*D-n
  eJ : J=z^2-2*n*z+2*D
  eL : L=2*u*D*(2*D+z^2)-2*n*D-(2*u-1)*D*k
  eN : N=8*D^2*n*u+(D+2*u*D*z-4*n*(u+1)*D)*k

set_option maxHeartbeats 1200000 in
theorem inverse (K J L N z s D₀ n₀ B W Z Y : ℝ)
    (hs : 0 < s) (es : s=6*z-2)
    (eD : D₀ = -4*z^3+3*z^2+2*K*z-J) (en : n₀= -z^2+2*z+2*K-3*J)
    (eB : B=s*(z^2-z)+n₀) (eW : W=(D₀+B)/2)
    (eZ : Z=2*W*(2*D₀+s*z^2)-2*n₀*D₀-L*s^2)
    (eY : Y=(W+D₀)*Z-2*W*D₀*B)
    (hF : n₀*Y^2=s*W*D₀*Z*(Z-D₀*B))
    (hG : N*s^3*B=8*D₀*n₀*W*B+(D₀*s+2*W*z*s-4*n₀*(W+D₀))*Z)
    (hD : 0 < D₀) (hB : 0 < B) (hZ : 0 < Z) (hn : 0 < 4*n₀) (hn' : 4*n₀ ≤ s)
    (hY : 0 ≤ Y) (hY' : Y < D₀*Z) :
    ∃ n D u k t, Chart K J L N z n D u k t := by
  let n := n₀/s
  let D := D₀/s
  let u := W/D₀
  let k := Z/(s*B)
  let t := Y/(D₀*Z)
  have d : 0 < D := by unfold D; positivity
  have h : 0 < k := by unfold k; positivity
  have nn : n₀=s*n := (mul_div_cancel₀ _ hs.ne').symm
  have dd : D₀=s*D := (mul_div_cancel₀ _ hs.ne').symm
  have ww : W=u*D₀ := (div_mul_cancel₀ _ hD.ne').symm
  have zz : Z=s*B*k := (mul_div_cancel₀ _ (by positivity : s*B ≠ 0)).symm
  have yy : Y=t*(D₀*Z) := (div_mul_cancel₀ _ (by positivity : D₀*Z ≠ 0)).symm
  have bb : B=(2*u-1)*D₀ := by linarith only [eW,ww]
  have hu : 1 < 2*u := by
    apply lt_of_mul_lt_mul_right _ hD.le
    linarith only [hB,bb]
  have et : k*(u+1-t)=2*u*D := by
    rw [yy,ww,dd,zz] at eY
    apply mul_left_cancel₀ (by positivity : s^2*D*B ≠ 0)
    linear_combination -eY
  have ef : n*t^2*k=u*(k-D) := by
    rw [yy,ww,dd,zz,nn] at hF
    apply mul_left_cancel₀ (by positivity : s^5*D^2*B^2*k ≠ 0)
    linear_combination hF
  have eu : u=1-t+2*n*t^2 := by
    apply mul_left_cancel₀ h.ne'
    linear_combination -et - 2*ef
  refine ⟨n,D,u,k,t,?_,?_,d,hu,h,by unfold t; positivity,
    (div_lt_one (by positivity : 0 < D₀*Z)).mpr hY',eu,?_,?_,?_,?_,?_,?_⟩
  · exact div_pos (by linarith) hs
  · apply le_of_mul_le_mul_left _ hs
    linarith only [hn',nn]
  · apply mul_left_cancel₀ hs.ne'
    rw [dd] at bb
    linear_combination eB-bb+nn
  · linear_combination et+ef
  · apply mul_left_cancel₀ hs.ne'
    rw [es] at dd nn ⊢
    linear_combination 3*(dd-eD) - (nn-en)
  · apply mul_left_cancel₀ hs.ne'
    rw [es] at dd nn ⊢
    linear_combination 2*(dd-eD) - 2*z*(nn-en)
  · rw [zz,bb,ww,dd,nn] at eZ
    apply mul_left_cancel₀ (pow_ne_zero 2 hs.ne')
    linear_combination eZ
  · rw [zz,ww,dd,nn] at hG
    apply mul_left_cancel₀ (by positivity : s^3*B ≠ 0)
    linear_combination hG
end Persistent
