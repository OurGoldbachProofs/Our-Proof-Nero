import Q484.Curve.FieldEndAction
import Q484.Curve.JacobianHigh

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj Matrix

theorem sigmaLatticeChow {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra F ℂ]
    {d : ℕ} (A : AbelianVariety F)
    (basis : Basis (Fin d) F (lieSpace A.variety A.origin))
    {M : Type} [AddCommGroup M] [Module ℚ M]
    [Module (ℚ ⊗[ℤ] fieldEndRing A F) M]
    (period : M →ₗ[ℚ] (Fin d → ℂ))
    (natural : ∀ (f : A.variety ⟶ A.variety) [IsMonHom f] (x : M),
      period (rationalTensor _ (fieldEnd A F f) • x) =
        (LinearMap.toMatrix basis basis (factorDifferential A A f)).map
          (algebraMap F ℂ) *ᵥ period x)
    (Λ : AddSubgroup M)
    (realize : ∀ f : Module.End ℂ (Fin d → ℂ),
      (∀ x ∈ Λ, ∃ y ∈ Λ, f (period x) = period y) →
      ∃ (g : A.variety ⟶ A.variety) (_ : IsMonHom g), ∀ v : Fin d → ℂ,
        f v = (LinearMap.toMatrix basis basis (factorDifferential A A g)).map
          (algebraMap F ℂ) *ᵥ v) :
    ∀ f : Module.End ℂ (Fin d → ℂ),
      (∀ x ∈ Λ, ∃ y ∈ Λ, f (period x) = period y) →
      ∃ u : (ℚ ⊗[ℤ] fieldEndRing A F), ∀ x : M, f (period x) = period (u • x) := by
  intro f hf
  obtain ⟨g,hg,he⟩ := realize f hf
  letI := hg
  exact ⟨rationalTensor _ (fieldEnd A F g), fun x => (he (period x)).trans (natural g x).symm⟩

end Q484.Curve
