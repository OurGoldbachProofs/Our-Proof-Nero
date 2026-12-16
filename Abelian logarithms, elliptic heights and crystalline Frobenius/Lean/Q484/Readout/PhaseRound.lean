import Q484.Smooth.EntryRound

namespace Q484.Readout
open Q484.Smooth
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Bounds and denominators on precisely the admissible shifts of shiftedFull. -/
theorem phaseRound {S I : Type*} (σ : K →+* ℂ) (i : K) (hi : σ i = Complex.I)
    (bits : ℕ) (ok : S → ℤ → Prop) (E : S → ℤ → Matrix I I ℂ)
    {a δ B : ℝ} (ha : ∀ t u, ok t u → ∀ j k, ‖E t u j k‖ ≤ a)
    (hδ : 2 / (2 : ℝ)^bits ≤ δ) (hB : a + δ ≤ B) :
    ∃ Z : S → ℤ → Matrix I I K,
      (∀ t u, ok t u → ∀ j k, ‖E t u j k - σ (Z t u j k)‖ ≤ δ) ∧
      (∀ t u, ok t u → ∀ j k,
        IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (Z t u j k)) ∧
      ∀ t u, ok t u → ∀ (τ : K →+* ℂ) j k, ‖τ (Z t u j k)‖ ≤ B := by
  classical
  have pick := fun t u (h : ok t u) =>
    gaussianDyadicEntryRound σ i hi bits (E t u) (ha t u h) hδ hB
  choose! Z hZ using pick
  refine ⟨Z, ?_, fun t u h j k => (hZ t u h j k).1, ?_⟩
  · intro t u h j k
    rw [norm_sub_rev]
    exact (hZ t u h j k).2.1.2.2
  · intro t u h τ j k
    exact ((hZ t u h j k).2.2 τ).trans ((add_le_add le_rfl hδ).trans hB)

/-- At a fixed embedding, round the factors before forming their product. -/
theorem phaseFactorRound {L J : Type*} {X : J → Type*}
    (σ : K →+* ℂ) (i : K) (hi : σ i = Complex.I) (bits : ℕ)
    (V : L → ∀ j, Matrix (X j) (X j) ℂ) (a b δ : J → ℝ)
    (ha : ∀ l j x y, ‖V l j x y‖ ≤ a j)
    (hδ : ∀ j, 2 / (2 : ℝ)^bits ≤ δ j * b j)
    (hb : ∀ j, a j + δ j * b j ≤ b j) :
    ∃ U : L → ∀ j, Matrix (X j) (X j) K,
      (∀ l j x y, entryApprox (b j) (δ j * b j) (σ (U l j x y)) (V l j x y)) ∧
      (∀ l j x y, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (U l j x y)) ∧
      ∀ (τ : K →+* ℂ) l j x y, ‖τ (U l j x y)‖ ≤ b j := by
  choose U hU using fun l j =>
    gaussianDyadicEntryRound σ i hi bits (V l j) (ha l j) (hδ j) (hb j)
  refine ⟨U, fun l j x y => (hU l j x y).2.1, fun l j x y => (hU l j x y).1, ?_⟩
  intro τ l j x y
  exact ((hU l j x y).2.2 τ).trans ((add_le_add le_rfl (hδ j)).trans (hb j))

end Q484.Readout
