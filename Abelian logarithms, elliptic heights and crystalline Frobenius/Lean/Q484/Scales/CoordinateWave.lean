import Q484.Scales.TensorScale
import Q484.Smooth.WaveTransfer

namespace Q484.Scales
open Q484.Smooth Filter

private theorem eventually_wave_power (d : ℕ) :
    ∀ᶠ U : ℕ in atTop, U ^ d ≤ 2 ^ U := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  change (n : ℝ) ^ d / 2 ^ n < 1 at hn
  have he := (div_lt_one (by positivity : (0 : ℝ) < 2 ^ n)).mp hn
  exact_mod_cast he.le

theorem eventually_pow_10000 : ∀ᶠ U : ℕ in atTop, U^10000 ≤ 2^U :=
  eventually_wave_power 10000

theorem coordinate_wave_card {U : ℕ} (hu : 2 ≤ U) :
    (waveIndices ((U : ℝ)^801)).card ≤ 2 * U^2403 := by
  rw [waveIndices, Finset.card_range, ← pow_mul]
  have floor_bound (d : ℕ) : 2 * ⌊(U : ℝ)^d / 2⌋₊ ≤ U^d := by
    have ht := Nat.floor_le (show 0 ≤ (U : ℝ)^d / 2 by positivity)
    have h : 2 * (⌊(U : ℝ)^d / 2⌋₊ : ℝ) ≤ (U : ℝ)^d := by linarith
    exact_mod_cast h
  have hf := floor_bound (801*3)
  have hp : 0 < U^(801*3) := pow_pos (by omega) _
  change 2 * ⌊(U : ℝ)^(801*3) / 2⌋₊ + 1 ≤ 2 * U^(801*3)
  omega

theorem coordinate_wave {U : ℕ} (hu : 2 ≤ U) (he : U^10000 ≤ 2^U) :
    (waveIndices ((U : ℝ)^801)).card ≤ 2^(U/4) ∧
    0 ≤ (U : ℝ)^801 ∧ (U : ℝ)^1203 ≤ ((U : ℝ)^801)^3 := by
  have hx : ((U : ℝ)^801)^3 = (U : ℝ)^2403 := by rw [← pow_mul]
  have huR : (1 : ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  refine ⟨?_, by positivity, (pow_le_pow_right₀ huR (show 1203 ≤ 2403 by decide)).trans hx.ge⟩
  have hc : 2 * U^2403 ≤ U^2404 := by
    exact (Nat.mul_le_mul_right (U^2403) hu).trans (pow_succ' U 2403).symm.le
  refine (coordinate_wave_card hu).trans (hc.trans ?_)
  have h4 : (U^2404)^4 * 2^3 ≤ (2^(U/4))^4 * 2^3 := by
    calc
      _ ≤ (U^2404)^4 * U^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 3)
      _ = U^(2404*4+3) := by rw [← pow_mul, ← pow_add]
      _ ≤ U^10000 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ 2^U := he
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! h
  exact (not_lt_of_ge h4) (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_left h (by decide)) (by decide))

theorem eventually_coordinate_wave : ∀ᶠ U : ℕ in atTop,
    (waveIndices ((U : ℝ)^801)).card ≤ 2^(U/4) ∧
    0 ≤ (U : ℝ)^801 ∧ (U : ℝ)^1203 ≤ ((U : ℝ)^801)^3 := by
  filter_upwards [eventually_ge_atTop 2, eventually_pow_10000] with U hu he
  exact coordinate_wave hu he

theorem grid_wave_quarter {k : ℕ} (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, 2 * smoothR m ≤ 2^(auxU k m / 4) := by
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
  rw [← Real.rpow_natCast (2:ℝ) (auxU k m / 4)]
  rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hn : (auxU k m : ℝ) ≤ 4 * ((auxU k m / 4 : ℕ) : ℝ) + 3 := by
    exact_mod_cast (show auxU k m ≤ 4 * (auxU k m / 4) + 3 by omega)
  have hu : X m ^ 7 ≤ (auxU k m : ℝ) :=
    (pow_le_pow_right₀ h1 (show 7 ≤ 10*k by omega)).trans (Nat.le_ceil _)
  have h8 : 8 * X m ^ 4 ≤ X m ^ 7 := by
    refine le_trans ?_ (pow_add (X m) 3 4).symm.le
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hm 3]) (by positivity)
  have h16 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hm 4
  linarith

theorem coordinate_grid_wave_card (m : ℕ) (hr : 1 ≤ smoothR m) :
    ((waveIndices (gridY m)).card : ℝ) ≤ 2 * smoothR m := by
  rw [waveIndices, Finset.card_range, gridY_cube]
  push_cast
  linarith [Nat.floor_le (show 0 ≤ smoothR m / 2 by linarith)]

theorem eventually_grid_wave_card {k : ℕ} (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, (waveIndices (gridY m)).card ≤ 2^(auxU k m / 4) := by
  filter_upwards [grid_wave_quarter hk, smooth_top.eventually (eventually_ge_atTop 1)]
    with m he hr
  exact_mod_cast (coordinate_grid_wave_card m hr).trans he

end Q484.Scales



