import Q484.Curve.SigmaDivisionHull
import Q484.Curve.SigmaBasisDifferential
import Q484.Curve.SigmaPeriodReal
import Q484.Curve.SigmaPeriodGenerators
import Q484.Curve.SigmaPeriodModule

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj Matrix ComplexConjugate
attribute [local instance] fieldPointModule endTensorModule endTensorTower endRatAlgebra
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000

theorem sigmaIntegralCp {k F : Type} [Field k] [CharZero k] [Field F] [CharZero F] [IsAlgClosed F] [Algebra F ℂ]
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
    (simple : sigmaGeoSimple A)
    (realize : ∀ f : Module.End ℂ (Fin d → ℂ),
      (∀ x ∈ AddSubgroup.closure (Set.range b), f x ∈ AddSubgroup.closure (Set.range b)) →
      ∃ (g : A.variety ⟶ A.variety) (_ : IsMonHom g), ∀ v : Fin d → ℂ,
        f v = (LinearMap.toMatrix basis basis (factorDifferential A A g)).map
          (algebraMap F ℂ) *ᵥ v)
    (fg : Module.Finite ℤ ↥(fieldEndRing A F)) [Module.Finite ℤ B.points]
    (small : finrank ℤ B.points < d) :
    letI := embedding.toAlgebra
    logPreimage (modelInclusion A B iso).range (A.basisLog basis p (PadicComplex p))
      (PadicComplex p) = divisionSet (modelInclusion A B iso).range := by
  classical
  let M := Submodule.span ℚ (Set.range b)
  letI : FiniteDimensional ℚ ↥M := FiniteDimensional.span_of_finite ℚ (Set.finite_range b)
  obtain ⟨ρ,deriv⟩ := sigmaBasisDifferential A basis (ff A)
  obtain ⟨I,tower,natural⟩ := sigmaPeriodModule A basis ρ deriv b stable
  letI : Module (ℚ ⊗[ℤ] fieldEndRing A F) M := I
  letI : IsScalarTower ℚ (ℚ ⊗[ℤ] fieldEndRing A F) M := tower
  obtain ⟨e,he⟩ := sigmaPeriodReal b
  exact sigmaDivisionHull A B iso main basis p embedding polar M.subtype e he natural ff simple
    (sigmaPeriodPoints b) (sigmaPeriodLattice b) rfl (sigmaPeriodSpan b)
    (fun f hf => realize f (sigmaPeriodPreserve b f hf)) fg small

end Q484.Curve
