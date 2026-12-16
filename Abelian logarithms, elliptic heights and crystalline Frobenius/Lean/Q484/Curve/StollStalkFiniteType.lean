import Q484.Curve.StollDVR
import Q484.Geometry.LieFinite

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
attribute [local instance] Lie.localAlgebra

theorem stollStalkFiniteType {k : Type} [Field k] (C : Over (Spec (.of k)))
    [LocallyOfFiniteType C.hom] (x : fieldSource k ⟶ C) :
    Algebra.EssFiniteType k (stollStalk C x) := by
  change (Lie.constants C x).EssFiniteType
  unfold Lie.constants
  have h : C.hom.appTop ≫ C.left.presheaf.germ ⊤ (pointSupport C x) trivial =
      (Spec (.of k)).presheaf.germ ⊤ (C.hom (pointSupport C x)) trivial ≫
        C.hom.stalkMap (pointSupport C x) :=
    (C.hom.germ_stalkMap ⊤ (pointSupport C x) trivial).symm
  rw [h, ← Category.assoc]
  have base : ∀ z : PrimeSpectrum k, ((Scheme.ΓSpecIso (.of k)).inv ≫
      (Spec (.of k)).presheaf.germ ⊤ z trivial).hom.EssFiniteType := by
    intro z
    have hz : z = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    subst z
    rw [← ΓSpecIso_hom_stalkClosedPointIso_inv, Iso.inv_hom_id_assoc]
    exact (RingHom.FiniteType.of_surjective _
      (stalkClosedPointIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective).essFiniteType
  exact (base (C.hom (pointSupport C x))).comp
    (LocallyOfFiniteType.stalkMap C.hom (pointSupport C x))

end Q484.Curve
