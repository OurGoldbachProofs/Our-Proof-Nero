import Mathlib

namespace Q484.Tensor
open NumberField

/-- A bounded archimedean box intersects any fractional ideal coset in a
finite set. A single integral multiplier works for the entire coset. -/
theorem discFinite {F : Type} [Field F] [NumberField F]
    (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (b : F) (R : ℝ) :
    {a : F | a - b ∈ I ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ a‖ ≤ R}.Finite := by
  classical
  obtain ⟨c, hc, clear⟩ := I.isFractional
  let d := algebraMap (𝓞 F) F c
  have hd : d ≠ 0 := by
    intro h
    apply (nonZeroDivisors.ne_zero hc)
    exact IsFractionRing.injective (𝓞 F) F (h.trans (map_zero _).symm)
  let bound := fun σ : F →ₐ[ℚ] ℂ => ‖σ d‖ * (|R| + ‖σ b‖)
  refine ((Embeddings.finite_of_norm_le F ℂ (∑ σ, bound σ)).image
    (fun y => y / d + b)).subset ?_
  rintro a ⟨ha, hσ⟩
  refine ⟨d * (a - b), ⟨?_, ?_⟩, by
    dsimp only
    rw [mul_div_cancel_left₀ _ hd, sub_add_cancel]⟩
  · obtain ⟨z, hz⟩ := clear (a - b) ha
    rw [Algebra.smul_def] at hz
    change IsIntegral ℤ (algebraMap (𝓞 F) F c * (a - b))
    rw [← hz]
    exact z.property
  · intro φ
    rw [map_mul, map_sub, norm_mul]
    refine le_trans ?_ (Finset.single_le_sum (f := bound)
      (fun σ _ => mul_nonneg (norm_nonneg _) (add_nonneg (abs_nonneg _) (norm_nonneg _)))
      (Finset.mem_univ φ.toRatAlgHom))
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add ((hσ φ.toRatAlgHom).trans (le_abs_self R)) le_rfl)) (norm_nonneg _)

end Q484.Tensor
