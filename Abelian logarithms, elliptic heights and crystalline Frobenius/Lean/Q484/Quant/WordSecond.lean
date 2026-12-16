import Q484.Quant.DiscEmbedding
import Q484.Tensor.SliceStream

namespace Q484.Quant
open Q484.Smooth Q484.Tensor
open scoped Classical

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem word_second {F : Type} [Field F] [NumberField F]
    {H m N s t U q : ℕ} {B X : ℝ}
    (hu : 8 ≤ U) (hb : m*s ≤ U) (ht : t ≤ U^100)
    (hw : Fintype.card (sliceData H m N s) ≤ 2^U)
    (hf : Module.finrank ℚ F ≤ 2^U) (hB : 1 ≤ B) (hx : B ≤ (2:ℝ)^X)
    (hq : (t:ℝ)*X + (U:ℝ)^395 ≤ q) :
    Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ)^(-(q : ℤ)) *
      (Real.sqrt (Fintype.card (SlicePaths H m N s t)) * B^t) ≤
      (2 : ℝ)^(-((U : ℝ)^390)) := by
  have hu8 : 8 ≤ (U : ℝ) := by exact_mod_cast hu
  have hu1 : 1 ≤ (U : ℝ) := by linarith
  have he : (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ) ≤ (2 : ℝ)^(U : ℝ) := by
    rw [AlgHom.card, Real.rpow_natCast]
    exact_mod_cast hf
  have hr : Real.sqrt (Fintype.card (SlicePaths H m N s t)) ≤ (2 : ℝ)^((U : ℝ)^102) := by
    rw [Fintype.card_congr (sliceStreams H m N s t)]
    have hs : 3*(m*s) + 2*U ≤ U^2 := by nlinarith
    have h := disc_stream_size (t := t) (bits := m*s) (W := ((U^2 : ℕ) : ℝ))
      hw (by exact_mod_cast hs)
    refine h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    rw [← Nat.cast_mul, ← Nat.cast_pow]
    exact Nat.cast_le.mpr ((Nat.mul_le_mul_right (U^2) ht).trans_eq (pow_add U 100 2).symm)
  have hz : (2 : ℝ)^(-(q : ℤ)) = (2 : ℝ)^(-(q : ℝ)) := by
    rw [zpow_neg, zpow_natCast, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  have h0 : 0 ≤ B := zero_le_one.trans hB
  rw [hz]
  calc
    _ ≤ (2 : ℝ)^(U : ℝ) * (2 : ℝ)^(-(q : ℝ)) *
        ((2 : ℝ)^((U : ℝ)^102) * ((2 : ℝ)^X)^t) := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h1 : (U : ℝ) ≤ (U : ℝ)^390 := by
        simpa using pow_le_pow_right₀ hu1 (by decide : 1 ≤ 390)
      have h2 : 8 * (U : ℝ)^390 ≤ (U : ℝ)^395 := by
        exact (mul_le_mul_of_nonneg_right hu8 (by positivity : 0 ≤ (U : ℝ)^390)).trans
          ((pow_succ' (U : ℝ) 390).symm.le.trans (pow_le_pow_right₀ hu1 (by decide)))
      linarith only [h1, h2, hq, pow_le_pow_right₀ hu1 (by decide : 102 ≤ 390),
        pow_nonneg (Nat.cast_nonneg (α := ℝ) U) 390]

end Q484.Quant
