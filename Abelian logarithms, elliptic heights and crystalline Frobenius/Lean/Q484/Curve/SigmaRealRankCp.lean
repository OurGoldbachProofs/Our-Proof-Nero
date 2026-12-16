import Q484.Curve.SigmaPeriodRankCp
import Q484.Curve.SigmaPeriodReal

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj Matrix ComplexConjugate
attribute [local instance] fieldPointModule endTensorModule endTensorTower endRatAlgebra
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000

theorem sigmaRealRankCp {k F : Type} [Field k] [CharZero k] [Field F] [CharZero F] [IsAlgClosed F] [Algebra F ℂ]
    [Algebra.IsAlgebraic ℚ F] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F] {d : ℕ}
    (A : AbelianVariety F) (B : AbelianVariety k) (iso : A.variety ≅ ambientBase B.variety F)
    [IsMonHom iso.hom] [IsMonHom iso.inv]
    (main : allPlacesAbelianLogarithm)
    (basis : Basis (Fin d) F (lieSpace A.variety A.origin))
    (p : ℕ) [Fact p.Prime] (embedding : F →+* PadicComplex p)
    (polar : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i], IsClosedImmersion i.left →
      ∃ (Y : AbelianVariety F) (φ : P.variety ⟶ Y.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (b : Basis (Fin (2*d)) ℝ (Fin d → ℂ))
    (stable : ∀ (f : A.variety ⟶ A.variety) [IsMonHom f] i,
      (LinearMap.toMatrix basis basis (factorDifferential A A f)).map
        (algebraMap F ℂ) *ᵥ b i ∈ AddSubgroup.closure (Set.range b))
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (simple : modelSimple A B iso)
    (fg : Module.Finite ℤ ↥(fieldEndRing A F)) [Module.Finite ℤ B.points]
    (proper : letI := embedding.toAlgebra
      Submodule.span (PadicComplex p) (A.basisLog basis p (PadicComplex p) ''
        ((modelInclusion A B iso).range : Set A.points)) ≠ ⊤) :
    letI := embedding.toAlgebra
    let Γ := (modelInclusion A B iso).range
    let log := A.basisLog basis p (PadicComplex p)
    let U := Submodule.span ℚ (rationalTensor A.points '' logPreimage Γ log (PadicComplex p))
    (finrank ℚ U = finrank ℤ B.points ∧ logPreimage Γ log (PadicComplex p) = divisionSet Γ) ∨
      finrank ℚ U = 2 * finrank ℤ B.points := by
  obtain ⟨h,hh⟩ := sigmaPeriodRealBasis b
  exact sigmaPeriodRankCp A B iso main basis p embedding polar b h hh stable ff simple fg proper

end Q484.Curve
