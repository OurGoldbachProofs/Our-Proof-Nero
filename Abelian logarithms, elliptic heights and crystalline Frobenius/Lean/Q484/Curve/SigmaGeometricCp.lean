import Q484.Curve.SigmaBasisCoordinate
import Q484.Curve.SigmaGeometricRank
import Q484.Curve.CpBasisLog
import Q484.Rank.ComplexPadic

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj Matrix ComplexConjugate
attribute [local instance] fieldPointModule endTensorModule endTensorTower endRatAlgebra
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000

theorem sigmaGeometricCp {k F : Type} [Field k] [CharZero k] [Field F] [CharZero F] [IsAlgClosed F] [Algebra F ℂ]
    [Algebra.IsAlgebraic ℚ F] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F] {d : ℕ}
    (A : AbelianVariety F) (B : AbelianVariety k) (iso : A.variety ≅ ambientBase B.variety F)
    [IsMonHom iso.hom] [IsMonHom iso.inv]
    (main : allPlacesAbelianLogarithm)
    (basis : Basis (Fin d) F (lieSpace A.variety A.origin))
    (p : ℕ) [Fact p.Prime] (embedding : F →+* PadicComplex p)
    (polar : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i], IsClosedImmersion i.left →
      ∃ (Y : AbelianVariety F) (φ : P.variety ⟶ Y.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    {M : Type} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    [Module (ℚ ⊗[ℤ] fieldEndRing A F) M] [IsScalarTower ℚ (ℚ ⊗[ℤ] fieldEndRing A F) M]
    (period : M →ₗ[ℚ] (Fin d → ℂ))
    (e : (ℂ ⊗[ℚ] M) ≃ₗ[ℂ] ((Fin d → ℂ) × (Fin d → ℂ)))
    (he : ∀ x : M, e ((1 : ℂ) ⊗ₜ[ℚ] x) = (period x, fun i => conj (period x i)))
    (natural : ∀ (f : A.variety ⟶ A.variety) [IsMonHom f] (x : M),
      period (rationalTensor _ (fieldEnd A F f) • x) =
        (LinearMap.toMatrix basis basis (factorDifferential A A f)).map
          (algebraMap F ℂ) *ᵥ period x)

    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (simple : sigmaGeoSimple A)
    {J : Type*} [Fintype J] (b : J → M)
    (Λ : AddSubgroup M) (gen : AddSubgroup.closure (Set.range b) = Λ)
    (hΛ : Submodule.span ℚ (Λ : Set M) = ⊤)
    (chow : ∀ f : Module.End ℂ (Fin d → ℂ),
      (∀ x ∈ Λ, ∃ y ∈ Λ, f (period x) = period y) →
      ∃ u : (ℚ ⊗[ℤ] fieldEndRing A F), ∀ x : M, f (period x) = period (u • x))
    (fg : Module.Finite ℤ ↥(fieldEndRing A F)) [Module.Finite ℤ B.points]
    (small : finrank ℤ B.points < d) :
    letI := embedding.toAlgebra
    logPreimage (modelInclusion A B iso).range (A.basisLog basis p (PadicComplex p))
      (PadicComplex p) = divisionSet (modelInclusion A B iso).range := by
  classical
  letI := embedding.toAlgebra
  obtain ⟨C,good,hc⟩ := A.trivialExtension.basisChart basis
  refine sigmaGeometricRank A B iso main C good p (complexPadic_dense p)
    (A.basisLog basis p (PadicComplex p)) (A.basisLog_normalized basis p (PadicComplex p) C good hc)
    polar period e he ?_ ff simple b Λ gen hΛ chow fg small
  intro f hf x
  rw [sigmaBasisCoordinateMatrix A basis C good hc f]
  exact natural f x

end Q484.Curve

