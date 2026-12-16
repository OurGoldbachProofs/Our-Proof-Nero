import Q484.Rank.BaseReduced
import Q484.Rank.BaseFieldTest
import Q484.Geometry.Galois

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {F : Type} [Field F] [CharZero F]
private theorem reduced_finite_tensor (L : Type) [Field L] [Algebra F L]
    (B : Type) [Field B] [Algebra F B] [Algebra.IsIntegral F B] [Algebra.FiniteType F B] :
    _root_.IsReduced (TensorProduct F L B) := by
  have : Algebra.IsAlgebraic F B := ⟨fun b => (Algebra.IsIntegral.isIntegral b).isAlgebraic⟩
  have : Algebra.FormallyUnramified F B :=
    Algebra.FormallyUnramified.of_isSeparable F B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

private theorem reduced_algebraic_tensor (L : Type) [Field L] [Algebra F L]
    (K : Type) [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] :
    _root_.IsReduced (TensorProduct F L K) := by
  apply _root_.IsReduced.tensorProduct_of_flat_of_forall_fg
  intro B hB
  letI : Algebra.FiniteType F B := B.fg_iff_finiteType.mp hB
  letI : Algebra.IsIntegral F B := by infer_instance
  exact @reduced_finite_tensor F _ _ L _ _ B
    (isField_of_isIntegral_of_isField' (R := F) (S := B) (Field.toIsField F)).toField
    (inferInstanceAs (Algebra F B)) (inferInstanceAs (Algebra.IsIntegral F B))
    (inferInstanceAs (Algebra.FiniteType F B))

theorem field_geometrically_reduced (K : Type) [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] : GeometricallyReduced (fieldSpecMap F K) := by
  constructor
  intro L inst y Z fst snd hp
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  letI : Algebra F L := φ.hom.toAlgebra
  let e := hp.isoPullback ≪≫ pullbackSymmetry _ _ ≪≫ pullbackSpecIso F L K
  letI := reduced_algebraic_tensor (F := F) L K
  exact isReduced_of_isOpenImmersion e.hom

private theorem reduced_field_pullback {X : Scheme.{0}} (f : X ⟶ Spec (.of F))
    [AlgebraicGeometry.IsReduced X] [IsLocallyNoetherian X]
    (K : Type) [Field K] [Algebra F K] [Algebra.IsAlgebraic F K] :
    AlgebraicGeometry.IsReduced (pullback f (fieldSpecMap F K)) := by
  letI := field_geometrically_reduced (F := F) K
  letI : Flat (fieldSpecMap F K) :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap F K))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) |>.1
  infer_instance

theorem fieldDoubleReduced (A : AbelianVariety F) (K : Type) [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] :
    AlgebraicGeometry.IsReduced (pullback (pullback.fst A.variety.hom (fieldSpecMap F K))
      (pullback.fst A.variety.hom (fieldSpecMap F K))) := by
  letI : AlgebraicGeometry.IsReduced (pullback A.variety.hom (fieldSpecMap F K)) :=
    reduced_smooth_scheme (pullback.snd A.variety.hom (fieldSpecMap F K))
  letI := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.variety.hom (fieldSpecMap F K))
  letI := reduced_field_pullback
    (pullback.fst A.variety.hom (fieldSpecMap F K) ≫ A.variety.hom) K
  exact isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso A.variety.hom
    (fieldSpecMap F K) (pullback.fst A.variety.hom (fieldSpecMap F K))).hom


theorem fieldEmbeddingsConjugate {K L : Type} [Field K] [Algebra F K]
    [IsAlgClosed K] [Algebra.IsAlgebraic F K] [Field L]
    (a b : Spec (.of L) ⟶ Spec (.of K))
    (h : a ≫ fieldSpecMap F K = b ≫ fieldSpecMap F K) :
    ∃ σ : K ≃ₐ[F] K, a ≫ (galoisArrow σ).left = b := by
  let u : K →+* L := (Spec.preimage a).hom
  let v : K →+* L := (Spec.preimage b).hom
  letI : Algebra K L := u.toAlgebra
  letI : Algebra F L := (u.comp (algebraMap F K)).toAlgebra
  letI : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hc : CommRingCat.ofHom (algebraMap F K) ≫ Spec.preimage a =
      CommRingCat.ofHom (algebraMap F K) ≫ Spec.preimage b := by
    rw [← Spec.map_inj, Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact h
  let w : K →ₐ[F] L := { v with
    commutes' := fun x => congrArg (fun g : CommRingCat.of F ⟶ CommRingCat.of L => g.hom x) hc.symm }
  letI : IsAlgClosure F K := ⟨inferInstance, inferInstance⟩
  let σ := w.restrictNormal' K
  refine ⟨σ, ?_⟩
  have he : CommRingCat.ofHom σ.toRingEquiv.toRingHom ≫ Spec.preimage a = Spec.preimage b := by
    apply CommRingCat.hom_ext
    ext x
    exact w.restrictNormal_commutes K x
  have he' := congrArg Spec.map he
  rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage] at he'
  exact he'

end Q484.Curve

