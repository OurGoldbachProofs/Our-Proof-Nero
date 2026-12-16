import Mathlib

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped MonoidalCategory

variable {K : Type} [Field K]
    (hred : ∀ (L R : Type) [Field L] [CommRing R] [Algebra K L] [Algebra K R]
      [Algebra.FiniteType K R] [_root_.IsReduced R], _root_.IsReduced (TensorProduct K L R))

include hred in
private theorem reduced_affine_extension {R : CommRingCat.{0}}
    (g : Spec R ⟶ Spec (.of K)) [hg : LocallyOfFiniteType g]
    [hr : AlgebraicGeometry.IsReduced (Spec R)] : GeometricallyReduced g := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  letI : Algebra K R := φ.hom.toAlgebra
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hg
  letI : Algebra.FiniteType K R := hg
  letI : _root_.IsReduced R := (affine_isReduced_iff R).mp hr
  constructor
  intro L inst y Z fst snd hp
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective y
  letI : Algebra K L := ψ.hom.toAlgebra
  let e := hp.isoPullback ≪≫ pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L R
  letI := hred L R
  exact isReduced_of_isOpenImmersion e.hom

private theorem flat_affine_field {R : CommRingCat.{0}} (g : Spec R ⟶ Spec (.of K)) :
    Flat g := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  letI : Algebra K R := φ.hom.toAlgebra
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

set_option backward.isDefEq.respectTransparency false in
include hred in
theorem reduced_product_of_extension (X : Over (Spec (.of K)))
    [AlgebraicGeometry.IsReduced X.left] [LocallyOfFiniteType X.hom] :
    AlgebraicGeometry.IsReduced (X ⊗ X).left := by
  change AlgebraicGeometry.IsReduced (pullback X.hom X.hom)
  letI := LocallyOfFiniteType.isLocallyNoetherian X.hom
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover _
    (X.left.affineCover.pullback₁ (pullback.snd X.hom X.hom))]
  intro i
  have hr : AlgebraicGeometry.IsReduced (X.left.affineCover.X i) :=
    isReduced_of_isOpenImmersion (X.left.affineCover.f i)
  letI := reduced_affine_extension hred (X.left.affineCover.f i ≫ X.hom) (hr := hr)
  letI := flat_affine_field (X.left.affineCover.f i ≫ X.hom)
  exact isReduced_of_isOpenImmersion
    (pullbackLeftPullbackSndIso X.hom X.hom (X.left.affineCover.f i)).hom

end Q484.Rank


