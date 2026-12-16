import Q484.Projection.Integral
import Q484.Geometry.Lie

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open MonObj MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj

namespace Q484.Local

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000

theorem closedPointStalkEquiv {K : Type} [Field K] [IsAlgClosed K]
    (A : Over (Spec (.of K))) [GrpObj A] [LocallyOfFiniteType A.hom]
    (e : fieldSource K ⟶ A) (x : A.left) (hx : x ∈ closedPoints A.left) :
    Nonempty (A.left.presheaf.stalk x ≃+* Lie.localRing A e) := by
  let a : 𝟙_ _ ⟶ A := e
  let b : 𝟙_ _ ⟶ A := Over.homMk _ ((pointEquivClosedPoint A.hom).symm ⟨x, hx⟩).2
  let u := (GrpObj.mulRight (A := A) a).symm ≪≫ GrpObj.mulRight (A := A) b
  have he : a ≫ u.hom = b := by
    dsimp only [Iso.trans_hom, Iso.symm_hom, u]
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    simp [comp_lift_assoc]
  have hs : pointSupport A e = e.left (IsLocalRing.closedPoint K) :=
    congrArg e.left (Subsingleton.elim (α := PrimeSpectrum K) _ _)
  have hu : u.hom.left (pointSupport A e) = x := by
    rw [hs]
    simpa [a, b, pointEquivClosedPoint] using congr(($he).left (IsLocalRing.closedPoint K))
  rw [← hu]
  exact ⟨(asIso (u.hom.left.stalkMap (pointSupport A e))).commRingCatIsoToRingEquiv⟩

theorem closedPointDimension {K : Type} [Field K] [IsAlgClosed K]
    (A : Over (Spec (.of K))) [GrpObj A] [LocallyOfFiniteType A.hom]
    (e : fieldSource K ⟶ A) (x : A.left) (hx : x ∈ closedPoints A.left) :
    ringKrullDim (A.left.presheaf.stalk x) = ringKrullDim (Lie.localRing A e) := by
  obtain ⟨f⟩ := closedPointStalkEquiv A e x hx
  exact ringKrullDim_eq_of_ringEquiv f

end Q484.Local
