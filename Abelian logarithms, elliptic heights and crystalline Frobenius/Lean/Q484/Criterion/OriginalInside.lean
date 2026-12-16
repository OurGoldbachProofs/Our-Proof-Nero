import Q484.Criterion.OriginalOutside

namespace Q484.Criterion

open NumberField
open scoped NumberField

variable {F : Type} [Field F] [NumberField F]

theorem original_inside (s : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (hs : ∀ v ∈ s, v.IsMaximal) (hH : (∏ v ∈ s, v ^ e v) ≠ 0)
    (η : F) (hη : η ∈ ((∏ v ∈ s, v ^ e v : Ideal (𝓞 F)) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F)⁻¹)
    (M : Ideal (𝓞 F)) (hM : M ∈ s)
    {K : Type*} [NormedField K] (σ : F →+* K)
    (hint : ∀ z : 𝓞 F, ‖σ (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ u : 𝓞 F, u ∉ M → ‖σ (algebraMap (𝓞 F) F u)‖ = 1)
    (b : 𝓞 F) (hb : b ∈ M ^ e M) (P : ℝ)
    (hP : 1 ≤ ‖σ (algebraMap (𝓞 F) F b)‖ * (2 : ℝ) ^ P) :
    ‖σ η‖ ≤ (2 : ℝ) ^ P := by
  classical
  obtain ⟨u,hu,hum⟩ := ideal_product_away (s.erase M) e
    (fun v hv => hs v (Finset.mem_of_mem_erase hv)) M (hs M hM) (Finset.notMem_erase _ _)
  have hbu : b * u ∈ ∏ v ∈ s, v ^ e v := by
    rw [← Finset.mul_prod_erase s (fun v => v ^ e v) hM]
    exact Ideal.mul_mem_mul hb hu
  obtain ⟨z,hz⟩ := inverse_integral _ hH η hη _ hbu
  have he := hint z
  rw [← hz, map_mul, map_mul, map_mul, norm_mul, norm_mul, hunit u hum, mul_one] at he
  calc
    ‖σ η‖ ≤ ‖σ η‖ * (‖σ (algebraMap (𝓞 F) F b)‖ * (2 : ℝ) ^ P) :=
      le_mul_of_one_le_right (norm_nonneg _) hP
    _ = (‖σ (algebraMap (𝓞 F) F b)‖ * ‖σ η‖) * (2 : ℝ) ^ P := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) he

end Q484.Criterion
