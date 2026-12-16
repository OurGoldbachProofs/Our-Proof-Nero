import Mathlib

namespace Q484.PositiveSection

variable {F B I : Type*} [Field F] [Algebra F ℂ] [CommRing B] [Algebra F B] [Fintype I]

/-- In the standard affine trivialization with homogeneous coordinates
[1:z], choose the unit frame with positive first coordinate. -/
noncomputable def frame (z : I → B) (φ : B →ₐ[F] ℂ) : ℂ :=
  ((Real.sqrt (1 + ∑ i, ‖φ (z i)‖ ^ 2))⁻¹ : ℝ)

theorem frame_ne (z : I → B) (φ : B →ₐ[F] ℂ) : frame z φ ≠ 0 := by
  unfold frame
  exact_mod_cast (show (Real.sqrt (1 + ∑ i, ‖φ (z i)‖ ^ 2))⁻¹ ≠ 0 by positivity)

theorem frame_bound (z : I → B) (φ : B →ₐ[F] ℂ) :
    ‖frame z φ‖⁻¹ ≤ 1 + ∑ i, ‖φ (z i)‖ := by
  classical
  unfold frame
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_inv]
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  have hs : ∑ i, ‖φ (z i)‖ ^ 2 ≤ (∑ i, ‖φ (z i)‖) ^ 2 := by
    rw [sq (∑ i, ‖φ (z i)‖), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => ‖φ (z j)‖) (fun j _ => norm_nonneg _) hi)
      (norm_nonneg _)
  nlinarith [show 0 ≤ ∑ i, ‖φ (z i)‖ by positivity]

noncomputable def affineEval (z : I → B) (M : ℕ) (s : B) (φ : B →ₐ[F] ℂ) : ℂ :=
  φ s * frame z φ ^ M

theorem affine_div (z : I → B) (M : ℕ) (s : B) (φ : B →ₐ[F] ℂ) :
    affineEval z M s φ / frame z φ ^ M = φ s :=
  mul_div_cancel_right₀ _ (pow_ne_zero M (frame_ne z φ))

theorem affine_growth (z : I → B) (M : ℕ) (s : B) {C : ℝ}
    (hs : ∀ φ : B →ₐ[F] ℂ, ‖affineEval z M s φ‖ ≤ C) (φ : B →ₐ[F] ℂ) :
    ‖φ s‖ ≤ C * (1 + ∑ i, ‖φ (z i)‖)^M := by
  rw [← affine_div z M s φ, norm_div, norm_pow, div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul (hs φ) (pow_le_pow_left₀ (by positivity) (frame_bound z φ) M)
    (by positivity) ((norm_nonneg _).trans (hs φ))

theorem combination_growth {J : Type*} [Fintype J] (z : I → B) (M : ℕ)
    (b : J → B) (c : J → ℂ) {C : ℝ}
    (hs : ∀ φ : B →ₐ[F] ℂ, ‖(∑ j, c j * φ (b j)) * frame z φ ^ M‖ ≤ C)
    (φ : B →ₐ[F] ℂ) :
    ‖∑ j, c j * φ (b j)‖ ≤ C * (1 + ∑ i, ‖φ (z i)‖)^M := by
  have he := mul_div_cancel_right₀ (∑ j, c j * φ (b j)) (pow_ne_zero M (frame_ne z φ))
  have ht := mul_le_mul (hs φ) (pow_le_pow_left₀ (by positivity) (frame_bound z φ) M)
    (by positivity) ((norm_nonneg _).trans (hs φ))
  rw [inv_pow, ← div_eq_mul_inv, ← norm_pow, ← norm_div, he] at ht
  exact ht

end Q484.PositiveSection

