module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The rational chart of Branch C (manuscript §§6.3–7). -/

namespace Sniep5.BranchC

section Field

variable {F : Type*} [Field F]

def edgeA (b k L h : F) : F := b * (k + L) * (L - h) / k
def edgeC (a k L h : F) : F := a * (k + L) * L / (k + h)
def edgeD (B N b k h : F) : F := B - N * (b - k) / (k + h)
def edgeE (B N b k : F) : F := B - N * (b - k) / k

theorem flow_sum_left (b h k L B : F) (hk : k ≠ 0) :
    edgeA b k L h + edgeE B (L * (L - h)) b k = B + (L - h) * (L + b) := by
  unfold edgeA edgeE
  field_simp
  ring

theorem flow_sum_right (b h k L B : F) (hkh : k + h ≠ 0) :
    edgeC (b + h) k L h + edgeD B (L * (L - h)) b k h = B + L * (L + b) := by
  unfold edgeC edgeD
  field_simp
  ring

theorem edge_difference_product (b h k B N : F) (hk : k ≠ 0) (hkh : k + h ≠ 0) :
    (B - edgeD B N b k h) * (B - edgeE B N b k) * (k * (k + h)) =
      N ^ 2 * (b - k) ^ 2 := by
  unfold edgeD edgeE
  field_simp
  ring

theorem product_residual (b h k B N Y : F) (hk : k ≠ 0) (hkh : k + h ≠ 0)
    (hY : Y * (k * (k + h)) = N ^ 2 * (b - k) ^ 2) :
    edgeD B N b k h * edgeE B N b k * (k * (k + h)) - B * ((b + h) * b) * N =
      (B ^ 2 + Y + 2 * B * N) * (k * (k + h)) -
        B * N * ((2 * b + h) * k + b * (b + 2 * h)) := by
  have hprod := edge_difference_product b h k B N hk hkh
  have hsum : (edgeD B N b k h + edgeE B N b k - 2 * B) * (k * (k + h)) =
      -N * (b - k) * (2 * k + h) := by
    unfold edgeD edgeE
    field_simp
    ring
  linear_combination hprod - hY + B * hsum

theorem second_elimination (b h k N Y : F) (hN : N ≠ 0)
    (hY : Y * (k * (k + h)) = N ^ 2 * (b - k) ^ 2) :
    (2 * b + h) * k = b ^ 2 - (Y - N ^ 2) * (k * (k + h)) / N ^ 2 := by
  field_simp
  linear_combination hY

theorem e_guard_identity [CharZero F] (b h k B N : F) (hk : k ≠ 0) (hkh : k + h ≠ 0) :
    k * (k + h) * (edgeE B N b k - (b + h) * N / (k + h)) =
      (B + N) * (k * (k + h)) - N * ((2 * b + h) * (k + h / 2) - h ^ 2 / 2) := by
  unfold edgeE
  field_simp
  ring

theorem e_guard_weak_endpoint (b h k N : F) (hk : k ≠ 0) (hkh : k + h ≠ 0) :
    edgeE N N b k - (b + h) * N / (k + h) =
      N * (k - b) * (2 * k + h) / (k * (k + h)) := by
  unfold edgeE
  field_simp
  ring

theorem cycle_product_ac (a b h k L : F) (hk : k ≠ 0) (hkh : k + h ≠ 0) :
    edgeA b k L h * edgeC a k L h =
      (a * b) * (k + L) ^ 2 * (L * (L - h)) / (k * (k + h)) := by
  unfold edgeA edgeC
  field_simp

theorem center_e2 [CharZero F] (b h L B : F) :
    (b + h) * b - (B + (L - h) * (L + b)) - B - (B + L * (L + b)) =
      (b + h) * b - 3 * B - 2 * (L - h / 2) * (L + b) := by ring

theorem center_e3 [CharZero F] (b h L B : F) :
    let t := 2 * b + h
    let j := L - h / 2
    let v := L + b
    let e2 := (b + h) * b - 3 * B - 2 * j * v
    let e3 := -b * (B + (L - h) * v) - t * B - (b + h) * (B + L * v)
    4 * t * j * v - 2 * t ^ 3 + 8 * t * e2 - 12 * e3 = (6 * j + t) * h ^ 2 := by
  dsimp
  ring

theorem center_e4 [CharZero F] (b h L B p Y : F) :
    (B + (L - h) * (L + b)) * (B + L * (L + b)) - Y - p * B + B ^ 2 =
      (B + (L - h / 2) * (L + b)) ^ 2 - h ^ 2 * (L + b) ^ 2 / 4 - p * B + B ^ 2 - Y := by
  ring

theorem center_e5_pre_elimination (b h k L B N : F) (hk : k ≠ 0) (hkh : k + h ≠ 0) :
    let a := b + h
    let t := a + b
    let p := a * b
    let R := k * (k + h)
    let W := B * p * (k + L) * N / R
    let e5 := B * (a * edgeD B N b k h + b * edgeE B N b k) + 2 * W
    (e5 - B * t * (B + N)) * R = B * N * (2 * p * L - b ^ 2 * h - h ^ 2 * k) := by
  dsimp [edgeD, edgeE]
  field_simp
  ring

end Field

section Ring

variable {F : Type*} [CommRing F]

def g (B N Y : F) : F := (B + N) * (B * N + Y)
def J (B N Y : F) : F := g B N Y + 2 * B * (Y - N ^ 2)
def Kc (t p B N Y : F) : F := p * J B N Y ^ 2 - 2 * B * Y * t ^ 2 * g B N Y

theorem product_bracket (B N Y : F) :
    2 * N * (B ^ 2 + 2 * B * N + Y) + J B N Y - 3 * g B N Y = 0 := by
  unfold J g
  ring

theorem J_decomposition (B N Y : F) :
    J B N Y = B * N * (B - N) + (3 * B + N) * Y := by
  unfold J g
  ring

end Ring

section Field

variable {F : Type*} [Field F] [CharZero F]

def Hc (t j z e5 B N Y : F) : F :=
  t * N * (e5 - B * t * (B + N)) - B * z * (Y - N ^ 2) - g B N Y * (t * j + z / 2)

def center (t p B N Y : F) : F := t / 2 - p * J B N Y / (t * g B N Y)
def reconstructedR (p B N Y : F) : F := 2 * B * N ^ 2 * p / g B N Y

theorem reconstruction_K_identity (t z p B N Y : F) (ht : t ≠ 0)
    (hg : g B N Y ≠ 0) (hp : p = (t ^ 2 - z) / 4) :
    center t p B N Y ^ 2 - z / 4 - reconstructedR p B N Y =
      p * Kc t p B N Y / (t ^ 2 * g B N Y ^ 2) := by
  simp only [center, reconstructedR, Kc]
  rw [show z = t ^ 2 - 4 * p by linear_combination 4 * hp]
  field_simp
  dsimp only [J]
  ring

theorem e_margin (t z p B N Y : F) (ht : t ≠ 0) (hg : g B N Y ≠ 0)
    (hBN : B + N ≠ 0) (hp : p = (t ^ 2 - z) / 4) :
    (B + N) * reconstructedR p B N Y - N * (t * center t p B N Y - z / 2) =
      N * p * (B - N) / (B + N) := by
  simp only [center, reconstructedR]
  rw [show z = t ^ 2 - 4 * p by linear_combination 4 * hp]
  field_simp
  unfold J g
  ring

/-- Solving the two product equations gives the chart's reconstructed radius and center. -/
theorem forward_reconstruction (b h k p B N Y : F) (hk : k ≠ 0) (hkh : k+h ≠ 0)
    (ht : 2*b+h ≠ 0) (hN : N ≠ 0) (hg : g B N Y ≠ 0)
    (hp : p = (b+h)*b)
    (hX : Y * (k*(k+h)) = N^2*(b-k)^2)
    (hDE : edgeD B N b k h * edgeE B N b k * (k*(k+h)) = B*p*N) :
    k*(k+h) = reconstructedR p B N Y ∧ k+h/2 = center (2*b+h) p B N Y := by
  have hprod := product_residual b h k B N Y hk hkh hX
  rw [← hp, hDE, sub_self] at hprod
  have htk := second_elimination b h k N Y hN hX
  have htk' : N^2*((2*b+h)*k-b^2) = -(Y-N^2)*(k*(k+h)) := by
    field_simp at htk
    linear_combination htk
  have hR : k*(k+h)*g B N Y = 2*B*N^2*p := by
    unfold g
    linear_combination -N*hprod + B*htk' - 2*B*N^2*hp
  refine ⟨(eq_div_iff hg).2 hR, ?_⟩
  unfold center
  field_simp
  have hgeometry : (2*b+h)*((2*b+h)/2 - (k+h/2)) = p - ((2*b+h)*k-b^2) := by
    rw [hp]
    ring
  have htk'' : ((2*b+h)*k-b^2)*g B N Y = -2*B*p*(Y-N^2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hN)
    linear_combination g B N Y * htk' - (Y-N^2)*hR
  unfold J
  linear_combination -2 * (g B N Y * hgeometry - htk'')

theorem center_e5_iff (t j z e5 B N Y : F) (ht : t ≠ 0) (hN : N ≠ 0) :
    Hc t j z e5 B N Y = 0 ↔
      e5 = B*t*(B+N) + (B*z*(Y-N^2) + g B N Y*(t*j+z/2))/(t*N) := by
  unfold Hc
  rw [← sub_eq_iff_eq_add', eq_div_iff (mul_ne_zero ht hN)]
  constructor <;> intro h <;> linear_combination h

/-- The forward (e_5) elimination, also usable in reverse when reconstructing the matrix. -/
theorem center_e5_elimination (t j h b k L p B N Y e5 : F)
    (hg : g B N Y ≠ 0) (hB : B ≠ 0) (hp : p ≠ 0) (hN : N ≠ 0)
    (hL : L = j + h / 2)
    (hR : (e5 - B * t * (B + N)) * reconstructedR p B N Y =
      B * N * (2 * p * L - b ^ 2 * h - h ^ 2 * k))
    (htk : t * k = b ^ 2 - 2 * B * p * (Y - N ^ 2) / g B N Y)
    (hgeom : p = b * (b + h)) (htrace : t = 2 * b + h) :
    Hc t j (h ^ 2) e5 B N Y = 0 := by
  have hcancel : t * p * h - t * b ^ 2 * h - h ^ 2 * b ^ 2 = p * h ^ 2 := by
    rw [hgeom, htrace]
    ring
  have hmul : (e5 - B * t * (B + N)) * (2 * N * p) =
      (2 * p * L - b ^ 2 * h - h ^ 2 * k) * g B N Y := by
    apply mul_left_cancel₀ (mul_ne_zero hB hN)
    rw [reconstructedR, ← mul_div_assoc, div_eq_iff hg] at hR
    linear_combination hR
  have htk' : (t * k - b ^ 2) * g B N Y = -2 * B * p * (Y - N ^ 2) := by
    field_simp at htk
    linear_combination htk
  unfold Hc
  apply mul_left_cancel₀ (mul_ne_zero (show (2 : F) ≠ 0 by norm_num) hp)
  rw [mul_zero]
  rw [hL] at hmul
  linear_combination t * hmul - h ^ 2 * htk' + g B N Y * hcancel

end Field

theorem e_guard_iff (b h k B N : ℝ) (hk : 0 < k) (hkh : 0 < k + h) :
    (b + h) * N / (k + h) ≤ edgeE B N b k ↔
      0 ≤ (B + N) * (k * (k + h)) - N * ((2 * b + h) * (k + h / 2) - h ^ 2 / 2) := by
  rw [← e_guard_identity b h k B N hk.ne' hkh.ne']
  exact sub_nonneg.symm.trans (mul_nonneg_iff_of_pos_left (mul_pos hk hkh)).symm

/-- At the weak endpoint the last guard and the two product relations force (k=b) and (X=0). -/
theorem weak_endpoint_iff (b h k B N Y : ℝ) (hb : 0 < b) (hh : 0 < h)
    (hk : 0 < k) (hkb : k ≤ b) (hB : 0 < B) (hN : 0 < N)
    (hguard : (b+h)*N/(k+h) ≤ edgeE B N b k)
    (hDE : edgeD B N b k h * edgeE B N b k * (k*(k+h)) = B*((b+h)*b)*N)
    (hY : Y*(k*(k+h)) = N^2*(b-k)^2) :
    (B = N ↔ k = b) ∧ (Y = 0 ↔ k = b) := by
  have hkh : 0 < k+h := by linarith
  constructor
  · constructor
    · intro he
      rw [he, ← sub_nonneg] at hguard
      rw [e_guard_weak_endpoint b h k N hk.ne' hkh.ne'] at hguard
      have hfactor : 0 < 2*k+h := by linarith
      by_contra hn
      have hlt := lt_of_le_of_ne hkb hn
      exact (not_lt_of_ge hguard) (div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hN (sub_neg.mpr hlt)) hfactor)
        (mul_pos hk hkh))
    · intro he
      subst k
      simp [edgeD, edgeE] at hDE
      apply mul_left_cancel₀ (mul_ne_zero hB.ne' (mul_pos hb (by linarith : 0 < b+h)).ne')
      linear_combination hDE
  · constructor
    · intro he
      rw [he, zero_mul, eq_comm, mul_eq_zero] at hY
      have hy := hY.resolve_left (pow_ne_zero 2 hN.ne')
      exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hy)).symm
    · intro he
      rw [← he, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at hY
      exact (mul_eq_zero.mp hY).resolve_right (mul_pos hk hkh).ne'

end Sniep5.BranchC
