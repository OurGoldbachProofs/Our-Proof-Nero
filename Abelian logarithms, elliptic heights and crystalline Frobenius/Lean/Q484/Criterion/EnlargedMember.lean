import Q484.Criterion.EnlargedIdeal
import Q484.Readout.DiscCover

namespace Q484.Criterion
open scoped NumberField nonZeroDivisors
open Q484.Readout

variable {F : Type} [Field F] [NumberField F]

theorem enlarged_member (q : ℕ) (s : Finset (Ideal (𝓞 F)))
    (e : Ideal (𝓞 F) → ℕ) (ξ : F) (hξ : ξ ∈ enlargedIdeal q s e) :
    ∃ η : F, η ∈ ((∏ v ∈ s, v ^ e v : Ideal (𝓞 F)) :
      FractionalIdeal (𝓞 F)⁰ F)⁻¹ ∧ ξ = 2 ^ q * η := by
  classical
  have he : ((∏ v ∈ s, v ^ e v : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) =
      ∏ v ∈ s, (v : FractionalIdeal (𝓞 F)⁰ F) ^ e v := by
    clear hξ
    induction s using Finset.induction_on with
    | empty => simp
    | @insert v s hv ih =>
      rw [Finset.prod_insert hv, Finset.prod_insert hv, FractionalIdeal.coeIdeal_mul,
        FractionalIdeal.coeIdeal_pow, ih]
  rw [he]
  exact FractionalIdeal.mem_singleton_mul.mp hξ

theorem enlargedIdeal_discCost (q : ℕ) (s : Finset (Ideal (𝓞 F)))
    (e : Ideal (𝓞 F) → ℕ) (hs : ∀ v ∈ s, v ≠ ⊥) :
    discCost (enlargedIdeal q s e) =
      Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q - (∑ v ∈ s, (e v : ℝ) * Real.logb 2 (Ideal.absNorm v : ℝ)) /
        (Module.finrank ℚ F : ℝ) := by
  rw [discCost, add_div, enlargedIdeal_logb q s e hs]
  ring

end Q484.Criterion
