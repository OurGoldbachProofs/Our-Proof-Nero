import Q484.PositiveSection.Cover
import Q484.PositiveSection.Affine

namespace Q484.PositiveSection
variable {F B I V G X ι : Type*} [Field F] [Algebra F ℂ] [CommRing B] [Algebra F B]
  [Fintype ι] [Fintype I] [AddCommGroup V] [Module ℂ V] [AddCommGroup G]

theorem frame_of_coordinates (z : ι → B) (φ : B →ₐ[F] ℂ) (h : ℂ)
    (w : ι → ℂ) (hw : ∀ i, w i = φ (z i) * h)
    (hu : ‖h‖^2 + ∑ i, ‖w i‖ ^ 2 = 1) :
    ‖h‖ = ‖frame z φ‖ := by
  have he : (1 + ∑ i, ‖φ (z i)‖ ^ 2) * ‖h‖ ^ 2 = 1 := by
    rw [add_mul, one_mul, Finset.sum_mul]
    simpa only [hw, norm_mul, mul_pow] using hu
  unfold frame
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hr := congrArg Real.sqrt he
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hr
  exact (inv_eq_of_mul_eq_one_right hr).symm

theorem chart_bound (z : ι → B) (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (h : X → ℂ) (s : X → G) (S : (B →ₐ[F] ℂ) → G)
    (cover : ∀ φ, ∃ x, ‖h x‖ = ‖frame z φ‖ ∧ s x = S φ)
    (d : ℕ) (C : ℝ)
    (hg : ∀ (m : I → ℤ) (R η : ℝ), 0 ≤ R → 0 < η →
      (∀ i, ‖(m i : ℂ)‖ ≤ R) → ∀ x, η ≤ ‖h x‖ →
        ‖character e exp m (s x)‖ ≤ Real.exp (C * R * (η ^ d)⁻¹)) :
    ∀ (m : I → ℤ) (R η : ℝ), 0 ≤ R → 0 < η →
      (∀ i, ‖(m i : ℂ)‖ ≤ R) → ∀ φ, η ≤ ‖frame z φ‖ →
        ‖character e exp m (S φ)‖ ≤ Real.exp (C * R * (η ^ d)⁻¹) := by
  intro m R η hR hη hm φ hφ
  obtain ⟨x, hx, hs⟩ := cover φ
  rw [← hs]
  exact hg m R η hR hη hm x (hx.symm ▸ hφ)
end Q484.PositiveSection
