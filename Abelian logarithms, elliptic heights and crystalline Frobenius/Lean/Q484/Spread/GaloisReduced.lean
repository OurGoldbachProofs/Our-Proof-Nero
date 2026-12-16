import Q484.Rank.BaseReduced
import Q484.Spread.Group
import Q484.Spread.Fpqc

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
namespace Q484.Spread

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable (F : Type) [Field F] [CharZero F]

private theorem finiteTensorReduced (L : Type) [Field L] [Algebra F L]
    (B : Type) [Field B] [Algebra F B] [Algebra.IsIntegral F B] [Algebra.FiniteType F B] :
    _root_.IsReduced (TensorProduct F L B) := by
  have : Algebra.IsAlgebraic F B := ⟨fun b => (Algebra.IsIntegral.isIntegral b).isAlgebraic⟩
  have : Algebra.FormallyUnramified F B := Algebra.FormallyUnramified.of_isSeparable F B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

theorem algebraicTensorReduced (L : Type) [Field L] [Algebra F L]
    (K : Type) [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] :
    _root_.IsReduced (TensorProduct F L K) := by
  apply _root_.IsReduced.tensorProduct_of_flat_of_forall_fg
  intro B hB
  let _ : Algebra.FiniteType F B := B.fg_iff_finiteType.mp hB
  let _ : Algebra.IsIntegral F B := by infer_instance
  exact @finiteTensorReduced F _ _ L _ _ B
    (isField_of_isIntegral_of_isField' (R := F) (S := B) (Field.toIsField F)).toField
    (inferInstanceAs (Algebra F B)) (inferInstanceAs (Algebra.IsIntegral F B))
    (inferInstanceAs (Algebra.FiniteType F B))

theorem algebraicFieldGeometricallyReduced (K : Type) [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] : GeometricallyReduced (fieldSpecMap F K) := by
  constructor
  intro L inst y Z fst snd hp
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  letI : Algebra F L := φ.hom.toAlgebra
  let e := hp.isoPullback ≪≫ pullbackSymmetry _ _ ≪≫ pullbackSpecIso F L K
  have := algebraicTensorReduced F L K
  exact isReduced_of_isOpenImmersion e.hom

variable {F} (K : Type) [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
  (X : Over (Spec (.of F))) [Smooth X.hom]

theorem galoisReduced :
    AlgebraicGeometry.IsReduced (pullback (baseChangeModel K X).proj
      (baseChangeModel K X).proj) := by
  let M := baseChangeModel K X
  have hs : Smooth (baseChange K X).hom := MorphismProperty.pullback_snd _ _ ‹Smooth X.hom›
  have hr := Q484.Rank.reduced_smooth_scheme (baseChange K X).hom
  have hn := LocallyOfFiniteType.isLocallyNoetherian (baseChange K X).hom
  have hf : Flat M.proj := M.proj_fpqc.1.2
  have hg : GeometricallyReduced M.proj :=
    MorphismProperty.of_isPullback (P := @GeometricallyReduced) M.cartesian.flip
      (algebraicFieldGeometricallyReduced F K)
  exact inferInstanceAs (AlgebraicGeometry.IsReduced (pullback M.proj M.proj))

end Q484.Spread
