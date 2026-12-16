import Mathlib

namespace Q484.ExtensionsFull

theorem point_cap {X Y coreBound R bound : ℝ} {U dim : ℕ}
    (hx : 4 ≤ X) (hu : 1 ≤ U) (hc : coreBound ≤ X^(4*U))
    (hr : 0 ≤ R) (hrx : R ≤ X^12) (hd : (dim : ℝ) ≤ X)
    (hb : 0 ≤ bound) (hby : bound ≤ Y) (hxy : X^(40*U) ≤ Y) :
    ((dim : ℝ) * bound + 1)^2 * R + coreBound ≤ Y^10 := by
  have hx1 : 1 ≤ X := by linarith
  have hy : X ≤ Y := by
    calc
      X = X^1 := by ring
      _ ≤ X^(40*U) := pow_le_pow_right₀ hx1 (by omega)
      _ ≤ Y := hxy
  have hy1 : 1 ≤ Y := hx1.trans hy
  have hy2 : 2 ≤ Y := by linarith
  have hcore : coreBound ≤ Y :=
    hc.trans ((pow_le_pow_right₀ hx1 (show 4*U ≤ 40*U by omega)).trans hxy)
  have hR : R ≤ Y :=
    hrx.trans ((pow_le_pow_right₀ hx1 (show 12 ≤ 40*U by omega)).trans hxy)
  have hsq : (dim : ℝ) * bound + 1 ≤ Y^3 := by
    calc
      _ ≤ Y * Y + Y^2 := add_le_add (mul_le_mul (hd.trans hy) hby hb (by linarith))
        (one_le_pow₀ hy1)
      _ = Y^2 * 2 := by ring
      _ ≤ Y^2 * Y := mul_le_mul_of_nonneg_left hy2 (sq_nonneg Y)
      _ = Y^3 := by ring
  calc
    _ ≤ (Y^3)^2 * Y + Y := add_le_add
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hsq 2) hR hr (sq_nonneg _)) hcore
    _ = Y^7 + Y := by ring
    _ ≤ Y^7 + Y^7 := by
      have h : Y^1 ≤ Y^7 := pow_le_pow_right₀ hy1 (by decide)
      exact add_le_add le_rfl (by simpa using h)
    _ = Y^7 * 2 := by ring
    _ ≤ Y^7 * Y := mul_le_mul_of_nonneg_left hy2 (by positivity)
    _ = Y^8 := by ring
    _ ≤ Y^10 := pow_le_pow_right₀ hy1 (by decide)

end Q484.ExtensionsFull
