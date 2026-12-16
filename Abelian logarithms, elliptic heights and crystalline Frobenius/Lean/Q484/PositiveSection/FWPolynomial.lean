import Q484.PositiveSection.FW
import Q484.PositiveSection.Polynomial

open Filter MvPolynomial
namespace Q484.PositiveSection
open Q484.Projection

variable {K B I σ ι : Type} [Field K] [Algebra K ℂ] [CommRing B] [Algebra K B]
    [Fintype I] {z : I → B} {t : σ → B} {w : ι → B} {δ : B}
    {D d g n : ℕ} {P Q : ℝ} {f : (Fin n → ℤ) → (B →ₐ[K] ℂ) → ℂ}

theorem section19.polynomial (hs : section19 g z f)
    (hbound : BoundAt K z t w δ D d P Q) :
    ∃ c : ℕ, ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
    Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
    ∀ (m : Fin n → ℤ) (L : ℝ), 1 ≤ L → (∀ k, ‖(m k : ℂ)‖ ≤ L) →
    let eta := (R j ^ b)⁻¹
    let H := C * (M j : ℝ)^g * Real.exp (C * L * (eta ^ c)⁻¹)
    ∃ p : MvPolynomial (σ ⊕ ι ⊕ Unit) ℂ,
      p.totalDegree ≤ D + d * (M j + 1) + 1 + 1 ∧
      (∀ x, (∀ i, ‖x i‖ = 1) → ‖eval x p‖ ≤ P * (H * (1 + eta⁻¹) * Q^(M j))) ∧
      (∀ k, ‖p.coeff k‖ ≤ P * (H * (1 + eta⁻¹) * Q^(M j))) ∧
      ∀ φ : B →ₐ[K] ℂ, φ δ ≠ 0 → 4 * eta ≤ ‖frame z φ‖ →
        ‖eval (Sum.elim (fun i => φ (t i))
          (Sum.elim (fun i => φ (w i)) (fun _ => (φ δ)⁻¹))) p - f m φ‖ ≤
          H * eta⁻¹ * (1/2 : ℝ)^(M j) := by
  obtain ⟨c, hs⟩ := hs
  refine ⟨c, ?_⟩
  filter_upwards [hs] with b hb
  intro R M hR hM
  obtain ⟨C, hC, hj⟩ := hb R M hR hM
  refine ⟨C, hC, ?_⟩
  filter_upwards [hj, hR.eventually (eventually_ge_atTop 0)] with j hj' hRj
  intro m L hL hm
  obtain ⟨s, hsize, herr⟩ := hj' m L hL hm
  have hr : 0 ≤ R j := hRj
  exact approximation_on_chart hbound (M j) s _ ((R j ^ b)⁻¹) _ (f m)
    (by positivity) hsize herr

end Q484.PositiveSection

