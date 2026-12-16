import Q484.Quant.DiscEmbedding

namespace Q484.Quant
open Q484.Tensor

set_option maxRecDepth 4096 in
theorem station_original_card {U b width : ℕ} (hU : 8 ≤ U) (hb : b ≤ U)
    (hw : width ≤ 2^U) :
    Real.sqrt (Fintype.card (StationStreams b width (U^100))) ≤
      (2 : ℝ)^((U : ℝ)^110) := by
  have hu : (8 : ℝ) ≤ U := by exact_mod_cast hU
  have hb' : (b : ℝ) ≤ U := by exact_mod_cast hb
  have hs : 3 * (b : ℝ) + 2 * U ≤ (U : ℝ)^10 := by
    calc
      _ ≤ (U : ℝ)^2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ U) (by decide : 2 ≤ 10)
  have he : ((U^100 : ℕ) : ℝ) * (U : ℝ)^10 = (U : ℝ)^110 := by
    rw [Nat.cast_pow, ← pow_add]
  exact (disc_stream_size (t := U^100) hw hs).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) he.le)

end Q484.Quant
