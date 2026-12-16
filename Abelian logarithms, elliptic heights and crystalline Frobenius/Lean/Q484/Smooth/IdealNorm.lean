import Q484.Smooth.Ideal

namespace Q484.Smooth

open scoped NumberField

variable {K α β : Type*} [Field K] [NumberField K]

/-- Paper lines 810–815, using natural logarithms and absolute field degree. -/
noncomputable def normalizedLogNorm (D : Ideal (𝓞 K)) : ℝ :=
  Real.log (Ideal.absNorm D : ℝ) / (Module.finrank ℚ K : ℝ)

theorem normalizedLogNorm_prod_pow (den : α → Ideal (𝓞 K)) (s : Finset α)
    (L : ℕ) (hne : ∀ a ∈ s, den a ≠ ⊥) :
    normalizedLogNorm ((∏ a ∈ s, den a) ^ L) =
      (L : ℝ) * ∑ a ∈ s, normalizedLogNorm (den a) := by
  have h : ∀ a ∈ s, (Ideal.absNorm (den a) : ℝ) ≠ 0 := by
    intro a ha
    exact Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (hne a ha))
  unfold normalizedLogNorm
  rw [map_pow, map_prod, Nat.cast_pow, Nat.cast_prod, Real.log_pow,
    Real.log_prod h, mul_div_assoc, Finset.sum_div]

theorem idealClearsPathsWithNorm (den : α → Ideal (𝓞 K)) (s : Finset α)
    (paths : Finset β) (length : β → ℕ) (x : (p : β) → Fin (length p) → K)
    (L : ℕ) (hne : ∀ a ∈ s, den a ≠ ⊥) (hlen : ∀ p ∈ paths, length p ≤ L)
    (hf : ∀ p ∈ paths, ∀ t, ∃ a ∈ s, IdealClears (den a) (x p t)) :
    ∃ D : Ideal (𝓞 K), D ≠ ⊥ ∧
      IdealClears D (∑ p ∈ paths, ∏ t, x p t) ∧
      normalizedLogNorm D = (L : ℝ) * ∑ a ∈ s, normalizedLogNorm (den a) := by
  refine ⟨(∏ a ∈ s, den a) ^ L, ?_, idealClearsPaths den s paths length x L hlen hf,
    normalizedLogNorm_prod_pow den s L hne⟩
  change (∏ a ∈ s, den a) ^ L ≠ 0
  exact pow_ne_zero L (Finset.prod_ne_zero_iff.mpr hne)

end Q484.Smooth
