import Q484.PositiveSection.Polynomial
import Q484.PositiveSection.Approximate
open scoped TensorProduct
namespace Q484.Projection
open MvPolynomial Q484.PositiveSection
variable {F B I σ ι : Type} [Field F] [Algebra F ℂ] [CommRing B] [Algebra F B]
    [Fintype I] {z : I → B} {t : σ → B} {w : ι → B} {δ : B} {D d : ℕ} {P Q : ℝ}

theorem cutoff_polynomial (hbound : BoundAt F z t w δ D d P Q)
    (f cut v : (B →ₐ[F] ℂ) → ℂ) (M g : ℕ) {η W V U G A L C K : ℝ}
    (hη : 0 < η) (hsmall : 2 * η ≤ 1) (hM : 1 ≤ (M : ℝ))
    (ha : 0 ≤ A) (hb : 0 ≤ L) (hc : 0 ≤ C) (hg : 0 ≤ G)
    (hD : 0 ≤ W) (hk : 0 < K)
    (hd : W ≤ A * η⁻¹ * (2 * η) ^ M * G)
    (hs : V ≤ (Real.sqrt (K * M))⁻¹ * W)
    (hm : ∀ x, 4 * η ≤ ‖frame z x‖ → ‖v x‖ ≤ C * (M : ℝ) ^ g * V)
    (hu : U ≤ L * G)
    (hcut : ∀ x, 2 * η ≤ ‖frame z x‖ → cut x = 1)
    (halg : ∃ s : B ⊗[F] ℂ, (∀ x, chartEval x s * frame z x ^ M =
      cut x * f x * frame z x ^ M - v x) ∧
      ∀ x, ‖chartEval x s * frame z x ^ M‖ ≤ C * (M : ℝ) ^ g * (U + V)) :
    let H := C * (M : ℝ)^g * ((L + (Real.sqrt K)⁻¹ * A * η⁻¹) * G)
    ∃ p : MvPolynomial (σ ⊕ ι ⊕ Unit) ℂ,
      p.totalDegree ≤ D + d * (M+1) + 1 + 1 ∧
      (∀ a, (∀ i, ‖a i‖ = 1) → ‖eval a p‖ ≤ P * (H * Q^M)) ∧
      (∀ k, ‖p.coeff k‖ ≤ P * (H * Q^M)) ∧
      ∀ φ : B →ₐ[F] ℂ, φ δ ≠ 0 → 4 * η ≤ ‖frame z φ‖ →
        ‖eval (Sum.elim (fun i => φ (t i)) (Sum.elim (fun i => φ (w i))
          (fun _ => (φ δ)⁻¹))) p - f φ‖ ≤
          (C * (Real.sqrt K)⁻¹ * A * (M : ℝ) ^ g * η⁻¹ * G) * (1/2 : ℝ)^M := by
  intro H
  obtain ⟨s, he, h⟩ := approximate (fun (s : B ⊗[F] ℂ) x => chartEval x s * frame z x ^ M)
    (frame z) f cut v M g hη hsmall hM ha hb hc hg hD hk hd hs hm hu hcut halg
  refine approximation_on_chart hbound M s H η _ f (by unfold H; positivity) h ?_
  intro φ hφ
  simpa only [mul_div_cancel_right₀ _ (pow_ne_zero M (frame_ne z φ))] using he φ hφ
end Q484.Projection
