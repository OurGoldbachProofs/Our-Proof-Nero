import Q484.Quant.LocalStationRead

namespace Q484.Quant
open NumberField Q484.Smooth Q484.Tensor Q484.Criterion
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {height rows sizeN window : ℕ}

theorem stationDenLog (F : Type) [Field F] [NumberField F] (b copies : ℕ) :
    (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ ((2 : F) ^ (b * copies))‖) /
      (Module.finrank ℚ F : ℝ) = (b : ℝ) * copies := by
  have hn : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have h2 : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  have hl : Real.logb 2 2 = 1 := div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  simp only [map_pow, map_ofNat, norm_pow, h2, Real.logb_pow, hl, mul_one,
    Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul, Nat.cast_mul]
  field_simp

theorem stationDen (b copies : ℕ)
    (endpoint : Matrix (sliceWords rows window × sliceEndpoint height rows sizeN window)
      (sliceEndpoint height rows sizeN window) F)
    (h : ∀ i j, IsIntegral ℤ ((2 : F)^b * endpoint i j)) :
    ∀ j, IsIntegral ℤ ((2 : F)^(b * copies) * stationTensor copies endpoint j) := by
  intro j
  rw [stationTensor_reindex, pow_mul]
  simp only [pathTensor, Matrix.of_apply]
  have hp : ((2 : F)^b)^copies = ∏ _i : Fin copies, (2 : F)^b := by simp
  rw [hp, ← Finset.prod_mul_distrib]
  exact IsIntegral.prod _ (fun _ _ => h _ _)

theorem stationDenClear (b copies : ℕ)
    (endpoint : Matrix (sliceWords rows window × sliceEndpoint height rows sizeN window)
      (sliceEndpoint height rows sizeN window) F)
    (h : ∀ i j, IsIntegral ℤ ((2 : F)^b * endpoint i j)) :
    let d := (2 : 𝓞 F) ^ (b * copies)
    d ≠ 0 ∧
    (∀ j, ∃ z : 𝓞 F, algebraMap (𝓞 F) F d * stationTensor copies endpoint j =
      algebraMap (𝓞 F) F z) ∧
    (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ (algebraMap (𝓞 F) F d)‖) /
      (Module.finrank ℚ F : ℝ) = (b : ℝ) * copies := by
  intro d
  have hd : algebraMap (𝓞 F) F d = (2 : F)^(b * copies) := by
    unfold d
    rw [map_pow, map_ofNat]
  refine ⟨pow_ne_zero _ two_ne_zero, ?_, ?_⟩
  · intro j
    rw [hd]
    exact ⟨⟨_, stationDen b copies endpoint h j⟩, rfl⟩
  · simp only [hd]
    exact stationDenLog F b copies

end Q484.Quant
