import Q484.Upper.Paired
import Q484.Criterion.OriginalApprox

namespace Q484.Upper
open Q484.Criterion Finset
open scoped Classical

variable {F G J : Type} [Field F] [NumberField F] [Fintype J]

noncomputable def conjugateModel (z : EuclideanSpace ℂ J) : EuclideanSpace ℂ J :=
  WithLp.toLp 2 (fun j => star (z j))

theorem conjugateModel_error (A : J → F) (σ : F →ₐ[ℚ] ℂ) (z : EuclideanSpace ℂ J) :
    ‖embeddedArray A (conjEmbedding σ) - conjugateModel z‖ =
      ‖embeddedArray A σ - z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change ‖star (σ (A j)) - star (z j)‖ ^ 2 = ‖σ (A j) - z j‖ ^ 2
  rw [← star_sub, norm_star]

theorem pairedModels (f : G → (F →ₐ[ℚ] ℂ)) (hf : Function.Injective f)
    (i : F) (hi : ∀ g, f g i = Complex.I) (s : Finset G)
    (A : J → F) (Z : G → EuclideanSpace ℂ J) (err : ℝ)
    (h : ∀ g ∈ s, ‖embeddedArray A (f g) - Z g‖ ≤ err) :
    ∃ models : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ J,
      (∀ g ∈ s, models (f g) = Z g) ∧
      (∀ g ∈ s, models (conjEmbedding (f g)) = conjugateModel (Z g)) ∧
      (∀ σ ∈ paired f s, ‖embeddedArray A σ - models σ‖ ≤ err) ∧
      (∀ σ ∉ paired f s, models σ = 0) := by
  have sep (a b : G) : f a ≠ conjEmbedding (f b) := by
    intro eq
    have him := congrArg (fun σ : F →ₐ[ℚ] ℂ => (σ i).im) eq
    change (f a i).im = -(f b i).im at him
    rw [hi, hi, Complex.I_im] at him
    norm_num at him
  let models : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ J := fun σ =>
    if h₁ : ∃ g ∈ s, f g = σ then Z h₁.choose
    else if h₂ : ∃ g ∈ s, conjEmbedding (f g) = σ then conjugateModel (Z h₂.choose)
    else 0
  have base (g : G) (hg : g ∈ s) : models (f g) = Z g := by
    have ex : ∃ a ∈ s, f a = f g := ⟨g, hg, rfl⟩
    unfold models
    rw [dite_eq_left ex, hf ex.choose_spec.2]
  have other (g : G) (hg : g ∈ s) :
      models (conjEmbedding (f g)) = conjugateModel (Z g) := by
    have no : ¬ ∃ a ∈ s, f a = conjEmbedding (f g) := by
      rintro ⟨a, _, eq⟩
      exact sep a g eq
    have ex : ∃ a ∈ s, conjEmbedding (f a) = conjEmbedding (f g) := ⟨g, hg, rfl⟩
    unfold models
    rw [dite_eq_right no, dite_eq_left ex, hf ((conjEmbedding_involutive F).injective ex.choose_spec.2)]
  refine ⟨models, base, other, ?_, ?_⟩
  · intro σ hσ
    rcases mem_union.mp hσ with hσ | hσ
    · obtain ⟨g, hg, rfl⟩ := mem_image.mp hσ
      rw [base g hg]
      exact h g hg
    · obtain ⟨g, hg, rfl⟩ := mem_image.mp hσ
      rw [other g hg, conjugateModel_error]
      exact h g hg
  · intro σ hσ
    unfold models
    rw [dite_eq_right (fun hx => hσ (mem_union.mpr (Or.inl (mem_image.mpr hx)))),
      dite_eq_right (fun hx => hσ (mem_union.mpr (Or.inr (mem_image.mpr hx))))]

end Q484.Upper
