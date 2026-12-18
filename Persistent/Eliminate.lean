module
public import Persistent.Inverse
public section
namespace Persistent
variable {K J L N z n D u k t : ℝ}
set_option maxHeartbeats 1800000 in
theorem eliminate (h : Chart K J L N z n D u k t) (hz : 1/2 < z)
    (s D₀ n₀ B W Z Y : ℝ)
    (es : s=6*z-2) (eD : D₀ = -4*z^3+3*z^2+2*K*z-J) (en : n₀= -z^2+2*z+2*K-3*J)
    (eB : B=s*(z^2-z)+n₀) (eW : W=(D₀+B)/2)
    (eZ : Z=2*W*(2*D₀+s*z^2)-2*n₀*D₀-L*s^2)
    (eY : Y=(W+D₀)*Z-2*W*D₀*B) :
    n₀*Y^2=s*W*D₀*Z*(Z-D₀*B) ∧ N*s^3*B=8*D₀*n₀*W*B+(D₀*s+2*W*z*s-4*n₀*(W+D₀))*Z ∧
    0<D₀ ∧ 0<B ∧ 0<Z ∧ 0<4*n₀ ∧ 4*n₀≤s ∧ 0≤Y ∧ Y<D₀*Z := by
  have hs : 0 < s := by linarith only [hz,es]
  have dd : D₀=s*D := by rw [eD,h.eK,h.eJ,es]; ring
  have nn : n₀=s*n := by rw [en,h.eK,h.eJ,es]; ring
  have bb : B=s*((2*u-1)*D) := by rw [eB,nn,h.ed]; ring
  have ww : W=s*u*D := by rw [eW,dd,bb]; ring
  have zz : Z=s*B*k := by rw [eZ,ww,dd,nn,bb,h.eL]; ring
  have et : k*(u+1-t)=2*u*D := by linear_combination k*h.eu+2*h.ek
  have yy : Y=t*D₀*Z := by
    rw [eY,zz,ww,dd]
    linear_combination s^2*D*B*et
  have ef : n*t^2*k=u*(k-D) := by linear_combination -k*h.eu-h.ek
  have hn := h.hn
  have hd := h.hd
  have hk := h.hk
  have ht := h.ht
  have hD : 0 < D₀ := by rw [dd]; positivity
  have hB : 0 < B := by rw [bb]; exact mul_pos hs (mul_pos (sub_pos.mpr h.hu) hd)
  have hZ : 0 < Z := by rw [zz]; positivity
  refine ⟨?_,?_,hD,hB,hZ,?_,?_,?_,?_⟩
  · rw [yy,zz,dd,nn,ww]
    linear_combination s^5*D^2*B^2*k*ef
  · rw [h.eN,zz,dd,nn,ww]; ring
  · rw [nn]; positivity
  · rw [nn]; linarith only [mul_le_mul_of_nonneg_left h.hn' hs.le]
  · rw [yy]; positivity
  · rw [yy,mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos hD hZ) h.ht'

theorem to_pair {r a b c d H : ℝ} (hz : 1/2 < z) (hlo : r*a ≤ H) (hhi : H ≤ d*(r+a-d))
    (h : Chart ((r+a)*(r+a-1)-(c*d-b*(c+d))-H)
    ((r+a-1)*H-(r+a)*(c*d-b*(c+d))-b*c*d) ((r+a)*(b*c*d)+(c*d-b*(c+d))*H)
    (b*c*d*H) z n D u k t) : pair r a b c d z H := by
  refine ⟨hz,hlo,hhi,?_⟩
  apply eliminate h hz <;> rfl
end Persistent
