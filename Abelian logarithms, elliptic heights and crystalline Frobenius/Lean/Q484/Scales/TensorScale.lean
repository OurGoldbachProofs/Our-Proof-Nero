import Q484.Scales.Paper
import Q484.Scales.TensorRank

namespace Q484.Scales
open Filter Asymptotics

noncomputable def gridY (m : ℕ) := smoothR m ^ (1/3:ℝ)
noncomputable def gridZ (m : ℕ) := smoothR m ^ (1/4:ℝ)

theorem gridY_cube (m : ℕ) : gridY m ^ 3 = smoothR m := by
  unfold gridY
  rw [← Real.rpow_mul_natCast (smoothR_pos m).le]
  norm_num

theorem grid_wave_cap {k : ℕ} (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, 2 * smoothR m ≤ 2^auxU k m := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : Tendsto X atTop atTop := by
    have h : Tendsto (fun m : ℕ => Real.log (m:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [tendsto_atTop.1 h (a * Real.log 2)] with m hm
    exact (le_div_iff₀ h₂).mpr hm
  filter_upwards [hx.eventually (eventually_ge_atTop 2),
    hx.eventually (eventually_ge_atTop (1 / Real.log 2))] with m hm he
  have h1 : 1 ≤ X m := by linarith
  have h0 : 0 < X m := by linarith
  have hl : Real.logb 2 (X m) ≤ X m ^ 2 := by
    rw [Real.logb, div_eq_mul_one_div, sq]
    exact mul_le_mul (by linarith [Real.log_le_sub_one_of_pos h0]) he (by positivity) h0.le
  have hl' : 0 ≤ Real.logb 2 (X m) := div_nonneg (Real.log_nonneg h1) h₂.le
  have hs : (Real.logb 2 (X m))^2 ≤ X m ^ 4 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ hl' hl 2
  unfold smoothR
  rw [← Real.rpow_natCast (2:ℝ) (auxU k m)]
  rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  refine le_trans ?_ (Nat.le_ceil ((X m)^(10*k)))
  refine le_trans ?_ (pow_le_pow_right₀ h1 (show 5 ≤ 10*k by omega))
  nlinarith [one_le_pow₀ h1 (n := 4), mul_le_mul_of_nonneg_right hm (pow_nonneg h0.le 4)]

theorem PaperScale.grid_scales {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop, 1024 ≤ auxU k (m i) ∧ 0 ≤ gridY (m i) ∧
      1 ≤ gridY (m i)^3 ∧ 2 * gridY (m i)^3 ≤ 2^auxU k (m i) ∧
      1 ≤ gridZ (m i) ∧ 32 * gridZ (m i) ≤ gridY (m i) ∧
      (auxU k (m i):ℝ)^1203 ≤ gridY (m i)^3 := by
  have hg := (tendsto_rpow_atTop (show (0:ℝ) < 1/12 by norm_num)).comp
    (smooth_top.comp h.m_top)
  have he := (h.U_R k ((1203:ℕ):ℝ) (show (0:ℝ) < 1 by norm_num)).def
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 1024),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    h.m_top.eventually (grid_wave_cap hk), hg.eventually (eventually_ge_atTop 32), he]
    with i hu hr hw hz he'
  have hp := smoothR_pos (m i)
  simp only [Real.rpow_natCast, Real.rpow_one, one_mul, Real.norm_eq_abs,
    abs_of_nonneg hp.le, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) (auxU k (m i))) 1203)] at he'
  rw [gridY_cube]
  refine ⟨hu, Real.rpow_nonneg hp.le _, hr, hw, Real.one_le_rpow hr (by norm_num), ?_, he'⟩
  unfold gridZ gridY
  calc
    _ ≤ smoothR (m i) ^ (1/12:ℝ) * smoothR (m i) ^ (1/4:ℝ) :=
      mul_le_mul_of_nonneg_right hz (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

end Q484.Scales
