import Q484.Scales.CoordinateRank
import Q484.Scales.Dyadic

namespace Q484.Scales
open Filter

theorem coordinate_original {m H n N s : ℕ} {D u : ℝ}
    (hu : 0 < u) (hn : 0 < n) (hd : H * (N:ℝ)^n ≤ D)
    (hD : 2*gridZ m ≤ D) (hR : 1 ≤ smoothR m)
    (hy : 64*gridZ m ≤ gridY m) (hz : 2*u^500 ≤ gridZ m)
    (hs : (2:ℝ)^s * smoothR m^20 ≤ N) :
    (coordinateRank H n N s (gridY m) (D/smoothR m^10) : ℝ) ≤ D/gridZ m ∧
    D/gridZ m ≤ D/(2*u^500) := by
  have hp := smoothR_pos m
  have hzp : 0 < gridZ m := by unfold gridZ; positivity
  have hd' : 0 < D := by linarith
  have hyr : gridY m ≤ smoothR m := by
    unfold gridY
    simpa using Real.rpow_le_rpow_of_exponent_le hR (show (1/3:ℝ) ≤ 1 by norm_num)
  have hbit : 16*(2*gridZ m)*2^s ≤ N := by
    rw [mul_comm]
    apply le_trans _ hs
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (show 16*(2*gridZ m) ≤ smoothR m by linarith).trans
      (by simpa using pow_le_pow_right₀ hR (by decide : 1 ≤ 20))
  have he : 4*(gridY m)^3*(2*gridZ m) ≤ smoothR m^10 := by
    rw [gridY_cube]
    calc
      _ = smoothR m * (8*gridZ m) := by ring
      _ ≤ smoothR m * smoothR m := mul_le_mul_of_nonneg_left (by linarith) hp.le
      _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ hR (by decide)
  have hr : 4*(gridY m)^3*(2*gridZ m)*(D/smoothR m^10) ≤ D := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm D]
    exact mul_le_mul_of_nonneg_right he hd'.le
  have hc := coordinateRank_small hn (by positivity : 0 < 2*gridZ m)
    (by rw [gridY_cube]; exact hR : 1 ≤ gridY m ^ 3)
    (by linarith) hbit hd (by positivity) hr
  refine ⟨?_, div_le_div_of_nonneg_left hd'.le (by positivity) hz⟩
  have h1 := (one_le_div (by positivity : 0 < 2*gridZ m)).mpr hD
  calc
    _ ≤ (⌈D/(2*gridZ m)⌉₊ : ℝ) := Nat.cast_le.mpr hc
    _ ≤ D/(2*gridZ m) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ 2*(D/(2*gridZ m)) := by linarith
    _ = _ := by field_simp

theorem PaperScale.grid_original {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ) :
    ∀ᶠ i in atTop, 64*gridZ (m i) ≤ gridY (m i) ∧
      2*(auxU k (m i):ℝ)^500 ≤ gridZ (m i) := by
  have hg := (tendsto_rpow_atTop (show (0:ℝ) < 1/12 by norm_num)).comp
    (smooth_top.comp h.m_top)
  have he := (h.U_R k ((500:ℕ):ℝ) (show (0:ℝ) < 1/4 by norm_num)).def
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [hg.eventually (eventually_ge_atTop 64), he] with i hi hi'
  have hp := smoothR_pos (m i)
  simp only [Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) (auxU k (m i))) 500),
    abs_of_nonneg (Real.rpow_nonneg hp.le (1/4:ℝ))] at hi'
  unfold gridZ gridY
  refine ⟨?_, by linarith⟩
  calc
    _ ≤ smoothR (m i) ^ (1/12:ℝ) * smoothR (m i) ^ (1/4:ℝ) :=
      mul_le_mul_of_nonneg_right hi (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

end Q484.Scales
