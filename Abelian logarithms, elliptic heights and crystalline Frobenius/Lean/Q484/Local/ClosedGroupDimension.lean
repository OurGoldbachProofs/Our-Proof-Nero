import Q484.Local.CotangentDimension
import Q484.Local.LieDimension
import Q484.Local.ClosedPointDimension
import Q484.Local.StalkBound

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped ENat

namespace Q484.Local

set_option backward.isDefEq.respectTransparency false

theorem closedGroupDimension {K : Type} [Field K] [IsAlgClosed K]
    (A : Over (Spec (.of K))) [GrpObj A] [LocallyOfFiniteType A.hom]
    (e : fieldSource K ⟶ A) :
    topologicalKrullDim A.left ≤ (Module.finrank K (lieSpace A e) : WithBot ℕ∞) := by
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : IsNoetherianRing (Lie.localRing A e) := by
    unfold Lie.localRing
    infer_instance
  apply stalkBound A
  intro x hx
  rw [closedPointDimension A e x hx]
  refine (cotangentDimension (Lie.localRing A e)).trans ?_
  exact_mod_cast cotangent_le_lie A e

end Q484.Local
