import Q484.PositiveSection.Affine

namespace Q484.Projection
open MvPolynomial Q484.PositiveSection
variable {I σ ι : Type} [Fintype I]
/-- The chart and generators are chosen before the complex embedding or the section. -/
def BoundAt (F : Type) [Field F] {B : Type} [CommRing B] [Algebra F B]
    (z : I → B) (t : σ → B) (w : ι → B) (δ : B) [Algebra F ℂ] (D d : ℕ) (P Q : ℝ) : Prop :=
  0 ≤ P ∧ 1 ≤ Q ∧
    ∀ (J : Type) [Fintype J] (M : ℕ) (s : J → B) (c : J → ℂ) (H : ℝ), 0 ≤ H →
    (∀ φ : B →ₐ[F] ℂ, ‖(∑ j, c j * φ (s j)) * frame z φ ^ M‖ ≤ H) →
    ∃ p : MvPolynomial (σ ⊕ ι ⊕ Unit) ℂ,
      p.totalDegree ≤ D + d * (M+1) + 1 + 1 ∧
      (∀ a, (∀ i, ‖a i‖ = 1) → ‖eval a p‖ ≤ P * (H * Q^M)) ∧
      (∀ k, ‖p.coeff k‖ ≤ P * (H * Q^M)) ∧
      ∀ φ : B →ₐ[F] ℂ, φ δ ≠ 0 →
        eval (Sum.elim (fun i => φ (t i))
          (Sum.elim (fun i => φ (w i)) (fun _ => (φ δ)⁻¹))) p = ∑ j, c j * φ (s j)

def SectionBounds (F : Type) [Field F] {B : Type} [CommRing B] [Algebra F B]
    (z : I → B) (t : σ → B) (w : ι → B) (δ : B) : Prop :=
  ∀ [Algebra F ℂ], ∃ (D d : ℕ) (P Q : ℝ), BoundAt F z t w δ D d P Q

end Q484.Projection
