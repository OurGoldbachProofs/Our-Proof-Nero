import Q484.Geometry.Lie

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry.Lie

universe u
variable {K : Type u} [Field K] {X Y : Over (Spec (.of K))}

set_option backward.isDefEq.respectTransparency false in
theorem augmentation_stalkMap (f : X ⟶ Y) (x : fieldSource K ⟶ X)
    (a : localRing Y (x ≫ f)) :
    augmentation X x (f.left.stalkMap (pointSupport X x) a) =
      augmentation Y (x ≫ f) a := by
  have he : pointSupport X x = x.left (IsLocalRing.closedPoint ↥(CommRingCat.of K)) :=
    congrArg x.left (Subsingleton.elim (α := PrimeSpectrum K) _ _)
  have h := f.left.stalkMap_congr_point_assoc (pointSupport X x)
    (x.left (IsLocalRing.closedPoint ↥(CommRingCat.of K))) he (Scheme.stalkClosedPointTo x.left)
  erw [← Scheme.stalkClosedPointTo_comp (R := CommRingCat.of K) x.left f.left] at h
  exact ConcreteCategory.congr_hom h a

set_option backward.isDefEq.respectTransparency false in
theorem augmentation_constants (Y : Over (Spec (.of K))) (y : fieldSource K ⟶ Y)
    (k : K) : augmentation Y y (constants Y y k) = k := by
  have hw : y.left ≫ Y.hom = 𝟙 (Spec (.of K)) := Over.w y
  have he : pointSupport Y y = y.left (IsLocalRing.closedPoint ↥(CommRingCat.of K)) :=
    congrArg y.left (Subsingleton.elim (α := PrimeSpectrum K) _ _)
  have h : (Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appTop ≫
      Y.left.presheaf.germ ⊤ (pointSupport Y y) trivial ≫
      (Y.left.presheaf.stalkCongr (.of_eq he)).hom ≫
      Scheme.stalkClosedPointTo y.left = 𝟙 (CommRingCat.of K) := by
    erw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.germ_stalkSpecializes_assoc,
      Scheme.germ_stalkClosedPointTo (R := CommRingCat.of K) y.left ⊤ trivial]
    rw [Iso.trans_hom, Functor.mapIso_hom]
    change (Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appTop ≫
      y.left.appTop ≫ ((Spec (.of K)).presheaf.map (𝟙 _) ≫
        (Scheme.ΓSpecIso (.of K)).hom) = _
    erw [(Spec (.of K)).presheaf.map_id (Opposite.op ⊤)]
    change (Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appTop ≫
      y.left.appTop ≫ (𝟙 _ ≫ (Scheme.ΓSpecIso (.of K)).hom) = _
    erw [Category.id_comp, ← Category.assoc Y.hom.appTop, ← Scheme.Hom.comp_appTop,
      hw, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
  unfold augmentation constants
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  have hh := ConcreteCategory.congr_hom h k
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hh
  exact hh

end Q484.Geometry.Lie


