import Q484.Curve.DominantSections
import Q484.Curve.ParameterIndependent
import Q484.Curve.TangentSpecialize

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {X : Over (Spec (.of F))} {A : AbelianVariety F}
    [IsIntegral X.left] [IsIntegral A.variety.left]

set_option maxHeartbeats 1500000 in
theorem dominant_dual_frame (p : ℕ) [Fact p.Prime]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [Algebra F L] {g : ℕ}
    (C : A.parameters (Fin g)) (good : A.goodParameters C)
    (f : X ⟶ A.variety) [IsDominant f.left]
    (U : X.left.Opens) [Nonempty U] [IsDomain Γ(X.left,U)]
    [Algebra.FiniteType F Γ(X.left,U)] (h : U ≤ f.left ⁻¹ᵁ C.U) :
    ∃ ev : Γ(X.left,U) →ₐ[F] F, ∀ w : Fin g → F,
      ∃ v : Γ(X.left,U) →ₐ[F] DualNumber F,
        (∀ a, (v a).fst = ev a) ∧
        ∀ j, (v (f.left.appLE C.U U h (C.coord j))).snd = w j :=
  tangent_specialize_exists _ (dominant_appLE_independent f C.U U h
    (parameter_independent p L C good))

end Q484.Curve
