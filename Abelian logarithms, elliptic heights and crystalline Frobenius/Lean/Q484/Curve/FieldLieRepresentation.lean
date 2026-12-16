import Q484.Curve.FieldEndRepresentation
import Q484.Curve.FieldEndLiftLaw
import Q484.Curve.DifferentialRing
import Q484.Curve.FieldEndOrder

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed F]

private theorem diffCongr (A : AbelianVariety F) (f g : A.variety ⟶ A.variety)
    [IsMonHom f] [IsMonHom g] (e : f = g) :
    factorDifferential A A f = factorDifferential A A g := by
  subst g
  rfl

set_option maxHeartbeats 1500000 in
theorem fieldLieRepresentation (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom] [IsMonHom iso.inv]
    (ff : A.MilneFiniteFlat) :
    ∃ R : fieldEndRing B F →+* Module.End F (lieSpace A.variety A.origin),
      ∀ g : B.variety ⟶ B.variety, ∀ [IsMonHom g],
        R (fieldEnd B F g) = factorDifferential A A (fieldEndLift A B iso g) := by
  refine fieldEndRepresentation B F (fieldEndDivisible A B iso ff)
    (fun g _ => factorDifferential A A (fieldEndLift A B iso g)) ?_ ?_ ?_
  · exact (diffCongr A _ _ (fieldEndLift_id A B iso)).trans (factorDifferential_id A)
  · intro f g _ _ _
    have : IsMonHom (fieldEndLift A B iso f * fieldEndLift A B iso g) := by
      rw [CategoryTheory.Hom.mul_def]
      infer_instance
    exact (diffCongr A _ _ (fieldEndLift_mul A B iso f g)).trans (factorDifferential_add A A _ _)
  · intro f g _ _
    exact (diffCongr A _ _ (fieldEndLift_comp A B iso g f)).trans (factorDifferential_comp A A A _ _)

end
end Q484.Curve
