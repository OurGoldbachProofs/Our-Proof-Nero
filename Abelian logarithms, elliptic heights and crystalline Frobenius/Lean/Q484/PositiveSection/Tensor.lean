import Q484.PositiveSection.Joint
open scoped TensorProduct
namespace Q484.PositiveSection
variable {F B I : Type} [Field F] [Algebra F ℂ] [CommRing B] [Algebra F B] [Fintype I]
noncomputable def chartEval (φ : B →ₐ[F] ℂ) : B ⊗[F] ℂ →ₐ[F] ℂ :=
  Algebra.TensorProduct.lift φ (AlgHom.id F ℂ) (fun _ _ => Commute.all _ _)

theorem tensor_expansion (s : B ⊗[F] ℂ) :
    ∃ (J : Type) (_ : Fintype J) (b : J → B) (c : J → ℂ),
      ∀ φ : B →ₐ[F] ℂ, chartEval φ s = ∑ j, c j * φ (b j) := by
  induction s using TensorProduct.induction_on with
  | zero => exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp⟩
  | tmul b c =>
    refine ⟨Unit, inferInstance, fun _ => b, fun _ => c, ?_⟩
    intro φ
    simp [chartEval, mul_comm]
  | add x y hx hy =>
    obtain ⟨J, hJ, b, c, hb⟩ := hx
    obtain ⟨L, hL, d, a, hd⟩ := hy
    refine ⟨J ⊕ L, inferInstance, Sum.elim b d, Sum.elim c a, ?_⟩
    intro φ
    rw [map_add, hb, hd, Fintype.sum_sum_type]
    rfl

theorem tensor_section (z : I → B) (M : ℕ) (s : B ⊗[F] ℂ) (f : (B →ₐ[F] ℂ) → ℂ)
    {C η ε : ℝ} (herr : ∀ φ : B →ₐ[F] ℂ, 4 * η ≤ ‖frame z φ‖ →
      ‖(chartEval φ s * frame z φ ^ M) / frame z φ ^ M - f φ‖ ≤ ε)
    (hs : ∀ φ : B →ₐ[F] ℂ, ‖chartEval φ s * frame z φ ^ M‖ ≤ C) :
    ∃ (J : Type) (_ : Fintype J) (b : J → B) (c : J → ℂ),
      (∀ φ : B →ₐ[F] ℂ, chartEval φ s = ∑ j, c j * φ (b j)) ∧
      (∀ φ : B →ₐ[F] ℂ, 4 * η ≤ ‖frame z φ‖ →
        ‖(∑ j, c j * φ (b j)) - f φ‖ ≤ ε) ∧
      (∀ φ : B →ₐ[F] ℂ, ‖(∑ j, c j * φ (b j)) * frame z φ ^ M‖ ≤ C) := by
  obtain ⟨J, hJ, b, c, he⟩ := tensor_expansion s
  refine ⟨J, hJ, b, c, he, ?_, ?_⟩
  · intro φ hφ
    rw [← he]
    simpa only [mul_div_cancel_right₀ _ (pow_ne_zero M (frame_ne z φ))] using herr φ hφ
  · intro φ
    rw [← he]
    exact hs φ
end Q484.PositiveSection
