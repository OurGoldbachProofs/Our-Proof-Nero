import Q484.Curve.SigmaBasisCoordinate

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj TensorProduct Matrix
attribute [local instance] endRatAlgebra
set_option maxHeartbeats 1300000

theorem sigmaBasisDifferential {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {d : ℕ} (A : AbelianVariety F)
    (basis : Basis (Fin d) F (lieSpace A.variety A.origin))
    (ff : A.MilneFiniteFlat) :
    ∃ ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →ₐ[ℚ] Module.End F (Fin d → F),
      ∀ f : A.variety ⟶ A.variety, ∀ [IsMonHom f],
      ρ (rationalTensor _ (fieldEnd A F f)) =
        Matrix.toLin' (LinearMap.toMatrix basis basis (factorDifferential A A f)) := by
  obtain ⟨C,good,hc⟩ := A.trivialExtension.basisChart basis
  obtain ⟨ρ,hr⟩ := geometricEndDifferential A C good ff
  refine ⟨ρ,?_⟩
  intro f hf
  rw [hr f, sigmaBasisCoordinateMatrix A basis C good hc f]

end Q484.Curve
