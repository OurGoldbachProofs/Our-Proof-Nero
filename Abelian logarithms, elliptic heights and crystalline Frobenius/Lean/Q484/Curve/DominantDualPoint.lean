import Q484.Curve.DominantDualFrame
import Q484.Curve.CurveDualPull
import Q484.Curve.DualPointLift

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {X : Over (Spec (.of F))} {A : AbelianVariety F}
    [IsIntegral X.left] [IsIntegral A.variety.left]

set_option maxHeartbeats 1500000 in
theorem dominant_dual_point (p : ℕ) [Fact p.Prime]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [Algebra F L] {g : ℕ}
    (C : A.parameters (Fin g)) (good : A.goodParameters C)
    (f : X ⟶ A.variety) [IsDominant f.left]
    (U : X.left.Opens) (hU : IsAffineOpen U) [Nonempty U] [IsDomain Γ(X.left,U)]
    [Algebra.FiniteType F Γ(X.left,U)] (h : U ≤ f.left ⁻¹ᵁ C.U) :
    ∃ x : fieldSource F ⟶ X, pointSupport X x ∈ U ∧ ∀ w : Fin g → F,
      ∃ q : dualFieldSource F ⟶ X, dualZeroSection F ≫ q.left = x.left ∧
      ∃ hq : ⊤ ≤ (q.left ≫ f.left) ⁻¹ᵁ C.U,
        ∀ j, (curveDualEval C.U (q.left ≫ f.left) hq (C.coord j)).snd = w j := by
  obtain ⟨ev,full⟩ := dominant_dual_frame p L C good f U h
  obtain ⟨x,hx,rfl⟩ := curvePointLift X U hU ev
  refine ⟨x,hx,?_⟩
  intro w
  obtain ⟨v,hv,hw⟩ := full w
  obtain ⟨q,hq,h0,eq⟩ := curveDualPointLift X U hU x hx v hv
  have hq' : ⊤ ≤ (q.left ≫ f.left) ⁻¹ᵁ C.U := fun z hz => h (hq hz)
  refine ⟨q,h0,hq',?_⟩
  intro j
  rw [← curveDualEval_pull f.left C.U U h q.left hq hq',eq]
  exact hw j

end Q484.Curve
