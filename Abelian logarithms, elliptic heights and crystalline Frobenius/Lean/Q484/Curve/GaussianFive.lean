import Q484.Curve.AbsoluteFive
import Q484.Curve.GaussianCoefficients
import Q484.Curve.SignedFive

namespace Q484.Curve
noncomputable section

private abbrev Qbar := AlgebraicClosure ℚ

/-- The compatibility is imposed before separating the rational coefficients.
The sign of the imaginary coefficient is determined by the action on i. -/
theorem gaussianFive_scalar (f g : Module.End ℚ sumZeroFive)
    (h : ∀ (σ : Qbar ≃ₐ[ℚ] Qbar) (x y : sumZeroFive),
      (∀ i, y.val (absoluteFive σ i) = x.val i) → ∀ i,
      ((f y).val (absoluteFive σ i) : Qbar) + (g y).val (absoluteFive σ i) * algebraicI =
        σ (((f x).val i : Qbar) + (g x).val i * algebraicI)) :
    ∃ a : ℚ, f = a • (1 : Module.End ℚ sumZeroFive) ∧ g = 0 := by
  have hp (σ : Qbar ≃ₐ[ℚ] Qbar) (hs : σ algebraicI = algebraicI)
      (x y : sumZeroFive) (he : ∀ i, y.val (absoluteFive σ i) = x.val i) (i : Fin 5) :
      (f y).val (absoluteFive σ i) = (f x).val i ∧
      (g y).val (absoluteFive σ i) = (g x).val i := by
    apply (gaussianCoefficients_eq_iff _ _ _ _).mp
    rw [h σ x y he i, map_add, map_mul, map_ratCast, map_ratCast, hs]
  have hn (σ : Qbar ≃ₐ[ℚ] Qbar) (hs : σ algebraicI = -algebraicI)
      (x y : sumZeroFive) (he : ∀ i, y.val (absoluteFive σ i) = x.val i) (i : Fin 5) :
      (f y).val (absoluteFive σ i) = (f x).val i ∧
      (g y).val (absoluteFive σ i) = -(g x).val i := by
    apply (gaussianCoefficients_eq_iff _ _ _ _).mp
    rw [h σ x y he i, map_add, map_mul, map_ratCast, map_ratCast, hs, Rat.cast_neg,
      neg_mul, mul_neg]
  refine sumZero_signed_end f g ?_ ?_ (absoluteFive algebraicConjAlg) ?_
  · intro p
    obtain ⟨σ,rfl⟩ := absoluteFiveSurjective p
    intro x y he i
    rcases algebraicI_sign σ with hs | hs
    · exact (hp σ hs x y he i).1
    · exact (hn σ hs x y he i).1
  · intro p
    obtain ⟨σ,rfl⟩ := absoluteFiveSurjective p
    rcases algebraicI_sign σ with hs | hs
    · exact Or.inl fun x y he i => (hp σ hs x y he i).2
    · exact Or.inr fun x y he i => (hn σ hs x y he i).2
  · exact fun x y he i => (hn algebraicConjAlg algebraicConjAlg_I x y he i).2

end
end Q484.Curve
