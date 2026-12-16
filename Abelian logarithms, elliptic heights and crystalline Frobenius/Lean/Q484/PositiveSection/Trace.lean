import Q484.PositiveSection.Tensor
import Q484.Projection.Bounds
open scoped TensorProduct
namespace Q484.Projection
open MvPolynomial Q484.PositiveSection
variable {F B I σ ι : Type} [Field F] [Algebra F ℂ] [CommRing B] [Algebra F B]
    [Fintype I] {z : I → B} {t : σ → B} {w : ι → B} {δ : B} {D d : ℕ} {P Q : ℝ}
theorem estimate_tensor_chart (hbound : BoundAt F z t w δ D d P Q) :
      ∀ (M : ℕ) (s : B ⊗[F] ℂ) (H : ℝ), 0 ≤ H →
      (∀ φ : B →ₐ[F] ℂ, ‖(chartEval φ s) * frame z φ ^ M‖ ≤ H) →
      ∃ p : MvPolynomial (σ ⊕ ι ⊕ Unit) ℂ,
        p.totalDegree ≤ D + d * (M+1) + 1 + 1 ∧
        (∀ t, (∀ i, ‖t i‖ = 1) → ‖eval t p‖ ≤ P * (H * Q^M)) ∧
        (∀ k, ‖p.coeff k‖ ≤ P * (H * Q^M)) ∧
        ∀ φ : B →ₐ[F] ℂ, φ δ ≠ 0 →
          eval (Sum.elim (fun i => φ (t i)) (Sum.elim (fun i => φ (w i)) (fun _ => (φ δ)⁻¹))) p =
            chartEval φ s := by
  obtain ⟨_, _, ht⟩ := hbound

  intro M s H hH hs
  obtain ⟨J, hJ, r, c, he⟩ := tensor_expansion s
  obtain ⟨p, hd, hv, hc, h⟩ := ht J M r c H hH (fun φ => by rw [← he]; exact hs φ)
  exact ⟨p, hd, hv, hc, fun φ hφ => (h φ hφ).trans (he φ).symm⟩

end Q484.Projection

