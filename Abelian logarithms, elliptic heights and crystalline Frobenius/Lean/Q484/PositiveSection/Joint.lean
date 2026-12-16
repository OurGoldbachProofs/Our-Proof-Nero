import Q484.PositiveSection.Affine

namespace Q484.PositiveSection

theorem affine_section {F B I J : Type*} [Field F] [Algebra F ℂ] [CommRing B]
    [Algebra F B] [Fintype I] [Fintype J] (z : I → B) (M : ℕ)
    (b : J → B) (c : J → ℂ) (f : (B →ₐ[F] ℂ) → ℂ) {C η ε : ℝ}
    (herr : ∀ φ : B →ₐ[F] ℂ, 4 * η ≤ ‖frame z φ‖ →
      ‖((∑ j, c j * φ (b j)) * frame z φ ^ M) / frame z φ ^ M - f φ‖ ≤ ε)
    (hs : ∀ φ : B →ₐ[F] ℂ, ‖(∑ j, c j * φ (b j)) * frame z φ ^ M‖ ≤ C) :
    (∀ φ : B →ₐ[F] ℂ, 4 * η ≤ ‖frame z φ‖ →
      ‖(∑ j, c j * φ (b j)) - f φ‖ ≤ ε) ∧
    ∀ φ : B →ₐ[F] ℂ, ‖∑ j, c j * φ (b j)‖ ≤ C * (1 + ∑ i, ‖φ (z i)‖)^M := by
  refine ⟨fun φ hφ => ?_, combination_growth z M b c hs⟩
  simpa only [mul_div_cancel_right₀ _ (pow_ne_zero M (frame_ne z φ))] using herr φ hφ

end Q484.PositiveSection
