
import Q484.Criterion.OriginalMultiplier
import Q484.Tensor.WordNorm
import Q484.Criterion.EnlargedMember
import Q484.Criterion.ScaledCover
import Q484.Criterion.OriginalApprox

namespace Q484.Criterion

open NumberField Q484.Readout Q484.Spectral
open scoped NumberField

variable {F J : Type} [Field F] [NumberField F] [Fintype J]

/-- One choice of multiplier supplies the original trace error, the
off-set dyadic divisibility and the selected nonarchimedean size bounds. -/
theorem clearAndSelect (cover : CenteredDiscCover F)
    (q : ℕ) (s : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (hs : ∀ v ∈ s, v.IsMaximal) (hn : ∀ v ∈ s, v ≠ ⊥)
    (R : Ideal (𝓞 F) → Subring F)
    (loc : ∀ m : Ideal (𝓞 F), m.IsMaximal → ∀ z u : 𝓞 F,
      u ∉ m → algebraMap (𝓞 F) F z / algebraMap (𝓞 F) F u ∈ R m)
    (K : ↥s → Type) [∀ v, NormedField (K v)] (τ : ∀ v, F →+* K v)
    (hint : ∀ v, ∀ z : 𝓞 F, ‖τ v (algebraMap (𝓞 F) F z)‖ ≤ 1)
    (hunit : ∀ v, ∀ u : 𝓞 F, u ∉ v.val → ‖τ v (algebraMap (𝓞 F) F u)‖ = 1)
    (b : ↥s → 𝓞 F) (hb : ∀ v, b v ∈ v.val ^ e v.val) (P : ℝ)
    (hP : ∀ v, 1 ≤ ‖τ v (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ) ^ P)
    (t : ℕ) (D : Ideal (𝓞 F)) (hD : D ≠ ⊥)
    (gain : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      2 * q + t * (discCost (D : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) + Real.logb 2 3) ≤
      (∑ v ∈ s, (e v : ℝ) * Real.logb 2 (Ideal.absNorm v : ℝ)) /
        (Module.finrank ℚ F : ℝ))
    (A : J → F) (Y : J → ℝ) (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    {δ M : ℝ} (realErr : ‖traceVector Y - traceVector (fun j => (σ₀ (A j)).re)‖ ≤ δ)
    (size : ∀ σ, ‖embeddedArray A σ‖ ≤ M) :
    ∃ d ∈ D, d ≠ 0 ∧ (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F d)‖ ≤ 3 * (2 : ℝ) ^ discCost (D : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)) ∧ ∃ η : F, (∀ v, ‖τ v η‖ ≤ (2 : ℝ)^P) ∧
      (∀ m : Ideal (𝓞 F), m.IsMaximal → m ∉ s →
        localMultiple (2 ^ q) (R m : Set F) (2 ^ q * η)) ∧
      ‖traceVector Y - rawVector (2 ^ q * η) ((algebraMap (𝓞 F) F d)^t • A)‖ ≤
        δ + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M := by
  obtain ⟨d,hd,h0,hmax,hav⟩ := Q484.Tensor.wordSmallDenominator cover D hD
  have hnz : algebraMap (𝓞 F) F d ≠ 0 := by
    intro h
    exact h0 (IsFractionRing.injective (𝓞 F) F (h.trans (map_zero _).symm))
  refine ⟨d, hd, h0, hmax, originalMultiplier cover q s e hs hn R loc K τ hint hunit b hb P hP
    ((algebraMap (𝓞 F) F d)^t) (pow_ne_zero _ hnz) ?_ A Y σ₀ hne realErr size⟩
  rw [enlargedIdeal_discCost q s e hn]
  have eq (σ : F →ₐ[ℚ] ℂ) :
      Real.logb 2 ‖σ ((algebraMap (𝓞 F) F d)^t)‖ =
        (t : ℝ) * Real.logb 2 ‖σ (algebraMap (𝓞 F) F d)‖ := by
    rw [map_pow, norm_pow, Real.logb, Real.logb, Real.log_pow, mul_div_assoc]
  simp only [eq, ← Finset.mul_sum, mul_div_assoc]
  have bound := mul_le_mul_of_nonneg_left hav (Nat.cast_nonneg (α := ℝ) t)
  linarith only [gain, bound]

end Q484.Criterion


