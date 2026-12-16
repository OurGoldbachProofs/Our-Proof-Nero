import Q484.Upper.Models

namespace Q484.Upper
open Q484.Criterion Finset
open scoped Classical

theorem paired_expansion {K G J : Type} [Field K] [NumberField K] [Fintype J]
    (f : G → (K →ₐ[ℚ] ℂ)) (hf : Function.Injective f)
    (i : K) (hi : ∀ g, f g i = Complex.I) (s : Finset G)
    (Z : G → EuclideanSpace ℂ J) (models : (K →ₐ[ℚ] ℂ) → EuclideanSpace ℂ J)
    (hm : ∀ g ∈ s, models (f g) = Z g)
    (hm' : ∀ g ∈ s, models (conjEmbedding (f g)) = conjugateModel (Z g))
    (hout : ∀ τ ∉ paired f s, models τ = 0) (ξ : K) :
    (∑ τ : K →ₐ[ℚ] ℂ, τ ξ • models τ) =
      ∑ g ∈ s, (f g ξ • Z g + star (f g ξ) • conjugateModel (Z g)) := by
  have hd : Disjoint (s.image f) (s.image (fun g => conjEmbedding (f g))) := by
    apply Finset.disjoint_left.mpr
    intro τ h1 h2
    obtain ⟨a, _, rfl⟩ := mem_image.mp h1
    obtain ⟨b, _, hb⟩ := mem_image.mp h2
    have h := congrArg (fun σ : K →ₐ[ℚ] ℂ => (σ i).im) hb
    change -(f b i).im = (f a i).im at h
    rw [hi, hi, Complex.I_im] at h
    norm_num at h
  have hcf : Function.Injective (fun g => conjEmbedding (f g)) :=
    (conjEmbedding_involutive K).injective.comp hf
  rw [← Finset.sum_subset (Finset.subset_univ (paired f s))
      (f := fun τ => τ ξ • models τ) (fun τ _ h => by rw [hout τ h, smul_zero])]
  unfold paired
  rw [sum_union hd, sum_image hf.injOn, sum_image hcf.injOn, ← sum_add_distrib]
  exact sum_congr rfl fun g hg => by rw [hm g hg, hm' g hg, conjEmbedding_apply]

end Q484.Upper
