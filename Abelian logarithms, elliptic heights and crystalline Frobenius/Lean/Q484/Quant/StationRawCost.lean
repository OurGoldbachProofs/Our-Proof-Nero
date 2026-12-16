import Q484.Quant.StationWaveCost

namespace Q484.Quant
open Q484.Local NumberField

theorem station_raw_cost {F : Type} [Field F] [NumberField F]
    {block rawBits waveRows : ℕ} {mass waveH Hrow L : ℝ}
    (hmass : 0 ≤ mass) (hh : 0 ≤ Hrow)
    (hb : ballThreshold F + block * Hrow ≤ rawBits * Real.log 2)
    (hw : (2 : ℝ)^mass * max 1 ((block.factorial : ℝ)^waveRows * (2 : ℝ)^rawBits) ≤ (2 : ℝ)^waveH)
    (hH : waveH ≤ L) :
    (rawBits : ℝ) ≤ L ∧ Real.log ((block.factorial : ℝ)^waveRows) ≤ L ∧ ballThreshold F ≤ L := by
  have h1 : (1:ℝ) ≤ (block.factorial : ℝ)^waveRows :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ block.factorial from Nat.factorial_pos block))
  have h2 : (1:ℝ) ≤ (2:ℝ)^rawBits := one_le_pow₀ (by norm_num)
  have h3 : (block.factorial : ℝ)^waveRows * (2 : ℝ)^rawBits ≤ (2 : ℝ)^waveH :=
    (le_max_right (1:ℝ) _).trans ((le_mul_of_one_le_left (show (0 : ℝ) ≤ max 1 ((block.factorial : ℝ)^waveRows * (2 : ℝ)^rawBits) by positivity)
      (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hmass)).trans hw)
  have h4 := Real.log_le_log (mul_pos (zero_lt_one.trans_le h1) (zero_lt_one.trans_le h2)) h3
  rw [Real.log_mul (zero_lt_one.trans_le h1).ne' (zero_lt_one.trans_le h2).ne',
    Real.log_rpow (by norm_num : (0:ℝ) < 2), show Real.log ((2:ℝ)^rawBits) = (rawBits:ℝ)*Real.log 2 by rw [Real.log_pow]] at h4
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hraw : (rawBits : ℝ) ≤ waveH :=
    le_of_mul_le_mul_right (by linarith only [h4, Real.log_nonneg h1]) hlog
  have hlog' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h5 := mul_le_of_le_one_right ((Nat.cast_nonneg rawBits).trans hraw) hlog'
  have h6 := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) rawBits) hlog'
  exact ⟨hraw.trans hH, by linarith only [h4, h5, hH, mul_nonneg (Nat.cast_nonneg (α := ℝ) rawBits) hlog.le],
    by linarith only [hb, h6, hraw, hH, mul_nonneg (Nat.cast_nonneg (α := ℝ) block) hh]⟩

end Q484.Quant
