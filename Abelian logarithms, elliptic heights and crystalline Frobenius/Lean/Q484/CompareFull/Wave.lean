import Q484.Scales.CoordinateWave

namespace Q484.CompareFull
open Q484.Scales Q484.Smooth

theorem waveCard (m : ℕ) :
    ((waveIndices (gridY m)).card : ℝ) ≤ 3 * smoothR m := by
  have hr : 1 ≤ smoothR m := Real.one_le_rpow (by norm_num) (sq_nonneg _)
  linarith [coordinate_grid_wave_card m hr]

theorem imagNonreal {B F : Type} [Field B] [NumberField B] [Field F] [NumberField F]
    [Algebra B F] (σ₀ : F →ₐ[ℚ] ℂ) (imag : B) (himag : imag ^ 2 = -1) :
    (σ₀ (algebraMap B F imag)).im ≠ 0 := by
  intro him
  have hs : σ₀ (algebraMap B F imag) ^ 2 = -1 := by
    rw [← map_pow, ← map_pow, himag, map_neg, map_one, map_neg, map_one]
  have hr := congrArg Complex.re hs
  simp [pow_two, Complex.mul_re, him] at hr
  nlinarith [sq_nonneg (σ₀ (algebraMap B F imag)).re]

end Q484.CompareFull
