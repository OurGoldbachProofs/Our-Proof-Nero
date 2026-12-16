import Mathlib

namespace Q484.Spectral
open Real

theorem logScalePower {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b)
    (h : a * (log x / log 2) = b * (log y / log 2)) :
    x = y ^ (b / a) := by
  have htwo : 0 < log 2 := Real.log_pos (by norm_num)
  have he : log x = log y * (b / a) := by
    field_simp at h ⊢
    linarith
  rw [Real.rpow_def_of_pos hy, ← he, Real.exp_log hx]

theorem logScalePower_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 = (0 : ℝ) ^ (b / a) :=
  (Real.zero_rpow (div_pos hb ha).ne').symm

end Q484.Spectral
