import Q484.Geometry.Points

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry

private theorem reduced_finite_tensor (L : Type) [Field L] [Algebra ℚ L]
    (B : Type) [Field B] [Algebra ℚ B] [Algebra.IsIntegral ℚ B] [Algebra.FiniteType ℚ B] :
    _root_.IsReduced (TensorProduct ℚ L B) := by
  have : Algebra.IsAlgebraic ℚ B := ⟨fun b => (Algebra.IsIntegral.isIntegral b).isAlgebraic⟩
  have : Algebra.FormallyUnramified ℚ B :=
    Algebra.FormallyUnramified.of_isSeparable ℚ B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

private theorem reduced_algebraic_tensor (L : Type) [Field L] [Algebra ℚ L]
    (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] :
    _root_.IsReduced (TensorProduct ℚ L K) := by
  apply _root_.IsReduced.tensorProduct_of_flat_of_forall_fg
  intro B hB
  letI : Algebra.FiniteType ℚ B := B.fg_iff_finiteType.mp hB
  letI : Algebra.IsIntegral ℚ B := by infer_instance
  exact @reduced_finite_tensor L _ _ B
    (isField_of_isIntegral_of_isField' (R := ℚ) (S := B) (Field.toIsField ℚ)).toField
    (inferInstanceAs (Algebra ℚ B)) (inferInstanceAs (Algebra.IsIntegral ℚ B))
    (inferInstanceAs (Algebra.FiniteType ℚ B))

private theorem field_geometrically_reduced (K : Type) [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] : GeometricallyReduced (fieldSpecMap ℚ K) := by
  constructor
  intro L inst y Z fst snd hp
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  letI : Algebra ℚ L := φ.hom.toAlgebra
  let e := hp.isoPullback ≪≫ pullbackSymmetry _ _ ≪≫ pullbackSpecIso ℚ L K
  letI := reduced_algebraic_tensor L K
  exact isReduced_of_isOpenImmersion e.hom

theorem reduced_field_pullback {X : Scheme.{0}} (f : X ⟶ Spec (.of ℚ))
    [AlgebraicGeometry.IsReduced X] [IsLocallyNoetherian X]
    (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] :
    AlgebraicGeometry.IsReduced (pullback f (fieldSpecMap ℚ K)) := by
  letI := field_geometrically_reduced K
  letI : Flat (fieldSpecMap ℚ K) :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap ℚ K))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) |>.1
  infer_instance

end Q484.Rank
