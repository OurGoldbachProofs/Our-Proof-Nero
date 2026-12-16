import Mathlib

namespace Q484.Compression

theorem fee_scale {fee dim rows card slots dirs : ℕ} {R : ℝ}
    (hR : 1 ≤ R) (hsize : 16 * (slots : ℝ) * (1 + dirs) ≤ R^5)
    (hr : R^8 ≤ rows) (hd : dim ≤ 2 * card)
    (h : ∀ r L : ℕ, 2*r^3*slots*(1+dirs) ≤ L → L ≤ rows →
      (L : ℝ) ≤ R^8 → 2*fee*r^3 ≤ dim) :
    (fee : ℝ) ≤ (card : ℝ) / R^3 := by
  let r := ⌈R⌉₊
  let L := 2*r^3*slots*(1+dirs)
  have h₀ : 0 < R := zero_lt_one.trans_le hR
  have hu : (r : ℝ) ≤ 2 * R := by
    have ht : (r : ℝ) < R + 1 := Nat.ceil_lt_add_one h₀.le
    linarith
  have hl : (L : ℝ) ≤ R^8 := by
    unfold L
    push_cast
    calc
      _ ≤ 2 * (2*R)^3 * slots * (1+(dirs:ℝ)) := by gcongr
      _ = R^3 * (16 * (slots:ℝ) * (1+dirs)) := by ring
      _ ≤ R^3 * R^5 := by gcongr
      _ = _ := by ring
  have hl' : L ≤ rows := by exact_mod_cast hl.trans hr
  have hf : fee * r^3 ≤ card := by
    have hh := (h r L le_rfl hl' hl).trans hd
    rw [Nat.mul_assoc] at hh
    exact Nat.le_of_mul_le_mul_left hh (by decide)
  rw [le_div_iff₀ (by positivity : 0 < R^3)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le (Nat.le_ceil R) 3)
    (Nat.cast_nonneg fee)).trans (by exact_mod_cast hf)

end Q484.Compression
