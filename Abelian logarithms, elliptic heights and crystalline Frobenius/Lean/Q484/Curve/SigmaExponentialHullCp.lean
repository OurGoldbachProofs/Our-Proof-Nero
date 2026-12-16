import Q484.Curve.SigmaIntegralCp
import Q484.Curve.SigmaExponentialFull
import Q484.Curve.SigmaExponentialFinite
import Q484.Curve.SigmaComplementPolar

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj Matrix ComplexConjugate
attribute [local instance] fieldPointModule endTensorModule endTensorTower endRatAlgebra
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000

theorem sigmaExponentialHullCp {k F : Type} [Field k] [CharZero k] [Field F] [CharZero F] [IsAlgClosed F] [Algebra F ℂ]
    [Algebra.IsAlgebraic ℚ F] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F] {d : ℕ}
    (A : AbelianVariety F) (B : AbelianVariety k) (iso : A.variety ≅ ambientBase B.variety F)
    [IsMonHom iso.hom] [IsMonHom iso.inv]
    (main : allPlacesAbelianLogarithm)
    (basis : Basis (Fin d) F (lieSpace A.variety A.origin))
    (p : ℕ) [Fact p.Prime] (embedding : F →+* PadicComplex p)
    (complement : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety F) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (E : SigmaExponential A basis)
    (full : E.full) (simple : sigmaGeoSimple A) [Module.Finite ℤ B.points]
    (small : finrank ℤ B.points < d) :
    letI := embedding.toAlgebra
    logPreimage (modelInclusion A B iso).range (A.basisLog basis p (PadicComplex p))
      (PadicComplex p) = divisionSet (modelInclusion A B iso).range := by
  exact sigmaIntegralCp A B iso main basis p embedding (sigmaComplementPolar complement)
    E.b E.stable sigmaMilneFiniteFlat simple (E.realize full)
    (E.finiteEnd p embedding (sigmaMilneFiniteFlat A)) small

end Q484.Curve
