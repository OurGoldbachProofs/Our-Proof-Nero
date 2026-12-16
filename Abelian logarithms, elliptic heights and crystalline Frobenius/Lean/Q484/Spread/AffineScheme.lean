import Q484.Spread.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q484.Spread

theorem affineSchemeDescent {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧
      ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of F)), IsAffine Y ∧ LocallyOfFiniteType g ∧
        ∃ e : X ≅ pullback g (Spec.map (CommRingCat.ofHom (algebraMap F K))),
          e.hom ≫ pullback.snd _ _ = f := by
  let a := Spec.preimage (X.isoSpec.inv ≫ f)
  have ha : Spec.map a = X.isoSpec.inv ≫ f := Spec.map_preimage _
  have ht : LocallyOfFiniteType (Spec.map a) := by rw [ha]; infer_instance
  have h : a.hom.FiniteType := HasRingHomProperty.Spec_iff.mp ht
  letI := a.hom.toAlgebra
  letI : Algebra.FiniteType K Γ(X, ⊤) := h
  obtain ⟨F, hF, S, b, hb, e, he⟩ := affineDescent K Γ(X, ⊤)
  refine ⟨F, hF, Spec S, Spec.map b, inferInstance,
    HasRingHomProperty.Spec_iff.mpr hb, X.isoSpec ≪≫ e, ?_⟩
  rw [Iso.trans_hom, Category.assoc, he]
  change X.isoSpec.hom ≫ Spec.map a = _
  rw [ha, Iso.hom_inv_id_assoc]

end Q484.Spread
