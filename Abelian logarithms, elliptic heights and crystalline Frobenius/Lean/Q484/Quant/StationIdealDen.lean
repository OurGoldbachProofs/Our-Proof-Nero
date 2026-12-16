import Q484.Quant.StationDen
import Q484.Division.Disc
import Q484.Tensor.WordNorm
import Q484.Smooth.Ideal

namespace Q484.Quant
open NumberField Q484.Smooth Q484.Tensor Q484.Criterion Q484.Readout Q484.Local Q484.Division
open scoped Classical

theorem stationIdealDenClear {F : Type} [Field F] [NumberField F]
    {height rows sizeN window : ℕ}
    (fw : complexBallApproximation F) (D : Ideal (𝓞 F)) (hne : D ≠ ⊥) (copies : ℕ)
    (endpoint : Matrix (sliceWords rows window × sliceEndpoint height rows sizeN window)
      (sliceEndpoint height rows sizeN window) F)
    (h : ∀ i j, IdealClears D (endpoint i j)) :
    ∃ d : 𝓞 F, let d' := d ^ copies;
      d' ≠ 0 ∧
      (∀ j, ∃ z : 𝓞 F, algebraMap (𝓞 F) F d' * stationTensor copies endpoint j =
        algebraMap (𝓞 F) F z) ∧
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ (algebraMap (𝓞 F) F d')‖) /
        (Module.finrank ℚ F : ℝ) ≤ (copies:ℝ) *
          (discCost (D : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) + Real.logb 2 3) := by
  obtain ⟨d, hd, hn, _, hav⟩ := wordSmallDenominator (centeredDiscCover_of_fw fw) D hne
  refine ⟨d, pow_ne_zero _ hn, ?_, ?_⟩
  · intro j
    have hc : IdealClears (D ^ copies) (stationTensor copies endpoint j) := by
      rw [stationTensor_reindex]
      simp only [pathTensor, Matrix.of_apply]
      exact idealClearsFinProduct _ (fun _ => h _ _)
    exact hc _ (Ideal.pow_mem_pow hd _)
  · simp only [map_pow, norm_pow, Real.logb_pow, ← Finset.mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hav (Nat.cast_nonneg _)

end Q484.Quant
