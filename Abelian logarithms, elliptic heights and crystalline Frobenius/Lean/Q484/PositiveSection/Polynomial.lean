import Q484.PositiveSection.Trace
import Q484.PositiveSection.Tensor
import Q484.Projection.Bounds
open scoped TensorProduct
namespace Q484.Projection
open MvPolynomial Q484.PositiveSection
variable {F B I σ ι : Type} [Field F] [Algebra F ℂ] [CommRing B] [Algebra F B]
    [Fintype I] {z : I → B} {t : σ → B} {w : ι → B} {δ : B} {D d : ℕ} {P Q : ℝ}
theorem approximation_on_chart (hbound : BoundAt F z t w δ D d P Q) :
      ∀ (M : ℕ) (s : B ⊗[F] ℂ) (H η ε : ℝ) (f : (B →ₐ[F] ℂ) → ℂ), 0 ≤ H →
      (∀ φ : B →ₐ[F] ℂ, ‖(chartEval φ s) * frame z φ ^ M‖ ≤ H) →
      (∀ φ : B →ₐ[F] ℂ, 4 * η ≤ ‖frame z φ‖ → ‖chartEval φ s - f φ‖ ≤ ε) →
      ∃ p : MvPolynomial (σ ⊕ ι ⊕ Unit) ℂ,
        p.totalDegree ≤ D + d * (M+1) + 1 + 1 ∧
        (∀ t, (∀ i, ‖t i‖ = 1) → ‖eval t p‖ ≤ P * (H * Q^M)) ∧
        (∀ k, ‖p.coeff k‖ ≤ P * (H * Q^M)) ∧
        ∀ φ : B →ₐ[F] ℂ, φ δ ≠ 0 →
          4 * η ≤ ‖frame z φ‖ → ‖eval (Sum.elim (fun i => φ (t i)) (Sum.elim (fun i => φ (w i)) (fun _ => (φ δ)⁻¹))) p -
            f φ‖ ≤ ε := by
  have ht := estimate_tensor_chart hbound

  intro M s H η ε f hH hs he
  obtain ⟨p, hd, hv, hc, h⟩ := ht M s H hH hs
  refine ⟨p, hd, hv, hc, ?_⟩
  intro φ hφ hh
  rw [h φ hφ]
  exact he φ hh

end Q484.Projection

