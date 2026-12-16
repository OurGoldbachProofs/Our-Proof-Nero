import Q484.Criterion.ConjugatePlaces

namespace Q484.Readout
open Q484.Criterion
open scoped ComplexConjugate

variable {K L : Type*} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L]

theorem imaginary_sign (σ : K →ₐ[ℚ] ℂ) {i : K} (hi : i^2 = -1) :
    σ i = Complex.I ∨ σ i = -Complex.I := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, hi, map_neg, map_one, Complex.I_sq]

theorem choose_imaginary (σ : K →ₐ[ℚ] ℂ) (h : ∃ i : K, i^2 = -1) :
    ∃ i : K, i^2 = -1 ∧ σ i = Complex.I := by
  obtain ⟨i, hi⟩ := h
  rcases imaginary_sign σ hi with hp | hn
  · exact ⟨i, hi, hp⟩
  · exact ⟨-i, by rw [neg_sq, hi], by rw [map_neg, hn, neg_neg]⟩

theorem imaginary_conj_iff (σ : K →ₐ[ℚ] ℂ) (i : K) :
    conjEmbedding σ i = -Complex.I ↔ σ i = Complex.I := by
  change conj (σ i) = -Complex.I ↔ _
  rw [← Complex.conj_I, (starRingEnd ℂ).injective.eq_iff]

theorem imaginary_neg_iff (σ : K →ₐ[ℚ] ℂ) (i : K) :
    σ i = -Complex.I ↔ conjEmbedding σ i = Complex.I := by
  simpa only [conjEmbedding_twice] using imaginary_conj_iff (conjEmbedding σ) i

theorem imaginary_extension (σ : K →ₐ[ℚ] ℂ) {i : K} (hi : σ i = Complex.I)
    (j : K →ₐ[ℚ] L) (τ : L →ₐ[ℚ] ℂ) (hτ : τ.comp j = σ) :
    τ (j i) = Complex.I ∧ conjEmbedding τ (j i) = -Complex.I := by
  have h : τ (j i) = Complex.I := by
    change (τ.comp j) i = _
    rw [hτ, hi]
  exact ⟨h, (imaginary_conj_iff τ _).mpr h⟩

theorem imaginary_algebraMap [Algebra K L] (σ : K →ₐ[ℚ] ℂ)
    {i : K} (hi : σ i = Complex.I) (τ : L →ₐ[ℚ] ℂ)
    (hτ : ∀ x, τ (algebraMap K L x) = σ x) :
    τ (algebraMap K L i) = Complex.I ∧
      conjEmbedding τ (algebraMap K L i) = -Complex.I := by
  exact ⟨(hτ i).trans hi, (imaginary_conj_iff τ _).mpr ((hτ i).trans hi)⟩

end Q484.Readout
