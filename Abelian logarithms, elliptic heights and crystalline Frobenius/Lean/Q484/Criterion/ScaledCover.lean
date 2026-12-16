import Q484.Criterion.OriginalCover

namespace Q484.Criterion

open NumberField Q484.Readout
open scoped NumberField

variable {F : Type} [Field F] [NumberField F]

/-- Compensate for clearing the denominators of the original array by d.
At each embedding divide both the desired center and radius by the
corresponding multiplier, using its modulus for the radius. -/
theorem scaledCover (cover : CenteredDiscCover F)
    (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (hne : I ≠ 0)
    (q : ℕ) (d : F) (hd : d ≠ 0)
    (hc : discCost I + (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ d‖) /
      (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ)) (σ₀ : F →ₐ[ℚ] ℂ) :
    ∃ ξ : F, ξ ∈ I ∧ ∀ σ : F →ₐ[ℚ] ℂ,
      ‖σ (ξ * d) - halfCenter σ₀ σ‖ ≤ (2 : ℝ) ^ (-(q : ℝ)) := by
  have hdeg : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < Module.finrank ℚ F from Module.finrank_pos).ne'
  have hw : (∑ _σ : F →ₐ[ℚ] ℂ, 1 / (Module.finrank ℚ F : ℝ) * (-(q : ℝ))) =
      -(q : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
    field_simp
  have hcost : discCost I ≤ ∑ σ : F →ₐ[ℚ] ℂ, 1 / (Module.finrank ℚ F : ℝ) *
      (-(q : ℝ) - Real.logb 2 ‖σ d‖) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hw]
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    exact le_sub_iff_add_le.mpr hc
  obtain ⟨ξ, hξ, h⟩ := cover I hne 0 (fun σ => halfCenter σ₀ σ / σ d)
    (fun σ => -(q : ℝ) - Real.logb 2 ‖σ d‖)
    (by intro σ; rw [halfCenter_conj, conjEmbedding_apply, star_div₀])
    (by intro σ; rw [conjEmbedding_apply, norm_star]) hcost
  refine ⟨ξ, by simpa using hξ, fun σ => ?_⟩
  have hn : σ d ≠ 0 := fun hz => hd (σ.injective (hz.trans (map_zero σ).symm))
  have hp : 0 < ‖σ d‖ := norm_pos_iff.mpr hn
  have hh := mul_le_mul_of_nonneg_right (h σ) hp.le
  rw [← norm_mul, sub_mul, div_mul_cancel₀ _ hn, ← map_mul,
    Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hp,
    div_mul_cancel₀ _ hp.ne'] at hh
  exact hh

end Q484.Criterion
