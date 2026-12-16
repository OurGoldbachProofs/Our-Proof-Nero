import Q484.Rank.ReducedExtension

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Q484.Rank

variable {F : Type} [Field F] [IsAlgClosed F]

private theorem binary_affine_reduced {R : CommRingCat.{0}}
    (g : Spec R ⟶ Spec (.of F)) [hg : LocallyOfFiniteType g]
    [hr : AlgebraicGeometry.IsReduced (Spec R)] : GeometricallyReduced g := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  letI : Algebra F R := φ.hom.toAlgebra
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hg
  letI : Algebra.FiniteType F R := hg
  letI : _root_.IsReduced R := (affine_isReduced_iff R).mp hr
  constructor
  intro L inst y Z fst snd hp
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective y
  letI : Algebra F L := ψ.hom.toAlgebra
  let e := hp.isoPullback ≪≫ pullbackSymmetry _ _ ≪≫ pullbackSpecIso F L R
  letI := reduced_extension F L R
  exact isReduced_of_isOpenImmersion e.hom

private theorem binary_affine_flat {R : CommRingCat.{0}} (g : Spec R ⟶ Spec (.of F)) :
    Flat g := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  letI : Algebra F R := φ.hom.toAlgebra
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

set_option backward.isDefEq.respectTransparency false in
theorem binary_reduced_of_reduced (X Y : Over (Spec (.of F)))
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [AlgebraicGeometry.IsReduced X.left] [AlgebraicGeometry.IsReduced Y.left] :
    AlgebraicGeometry.IsReduced (pullback X.hom Y.hom) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian X.hom
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover _
    (Y.left.affineCover.pullback₁ (pullback.snd X.hom Y.hom))]
  intro i
  have hr : AlgebraicGeometry.IsReduced (Y.left.affineCover.X i) :=
    isReduced_of_isOpenImmersion (Y.left.affineCover.f i)
  letI := binary_affine_reduced (Y.left.affineCover.f i ≫ Y.hom) (hr := hr)
  letI := binary_affine_flat (Y.left.affineCover.f i ≫ Y.hom)
  exact isReduced_of_isOpenImmersion
    (pullbackLeftPullbackSndIso X.hom Y.hom (Y.left.affineCover.f i)).hom

theorem binary_reduced (X Y : Over (Spec (.of F)))
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [IsIntegral X.left] [IsIntegral Y.left] :
    AlgebraicGeometry.IsReduced (pullback X.hom Y.hom) :=
  binary_reduced_of_reduced X Y

end Q484.Curve
