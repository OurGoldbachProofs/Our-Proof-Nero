import Q484.Projection.TotalOpen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Q484.Projection

universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

noncomputable def preimageRing :
    Γ(X, f ⁻¹ᵁ U) ≃+* Γ(pullback U.ι f, ⊤) :=
  ((f ⁻¹ᵁ U).topIso.symm ≪≫
    (Scheme.Γ.mapIso (preimageIso f U).op).symm).commRingCatIsoToRingEquiv

theorem preimageRing_apply (r : Γ(X, f ⁻¹ᵁ U)) :
    preimageRing f U r = (preimageIso f U).inv.appTop ((f ⁻¹ᵁ U).topIso.inv r) := rfl

theorem preimageRing_app (r : Γ(Y, U)) :
    preimageRing f U (f.app U r) = (pullback.fst U.ι f).appTop (U.topIso.inv r) := by
  have h : (preimageIso f U).inv ≫ (f ∣_ U) = pullback.fst U.ι f := by
    rw [← preimageIso_fst, Iso.inv_hom_id_assoc]
  have ht : (f ∣_ U).appTop = U.topIso.hom ≫ f.app U ≫ (f ⁻¹ᵁ U).topIso.inv := by
    rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appTop,
      Scheme.Hom.resLE_app_top, Scheme.Hom.appLE_eq_app]
  have he : f.app U ≫ (f ⁻¹ᵁ U).topIso.inv ≫ (preimageIso f U).inv.appTop =
      U.topIso.inv ≫ (pullback.fst U.ι f).appTop := by
    rw [← h, Scheme.Hom.comp_appTop, ht]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom he r

end Q484.Projection
