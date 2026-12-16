import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace Q484.Spread

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

theorem finiteTypeModel [CharZero K] [Algebra.IsAlgebraic ℚ K] [Algebra.FiniteType K R] :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧
      ∃ (S : Type) (_ : CommRing S) (_ : Algebra F S),
        Algebra.FinitePresentation F S ∧ Nonempty ((K ⊗[F] S) ≃ₐ[K] R) := by
  let : Algebra.FinitePresentation K R :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨n, m, ⟨P⟩⟩ := Algebra.Presentation.exists_presentation_fin K R
  let F := IntermediateField.adjoin ℚ P.coeffs
  let : Finite P.coeffs := P.finite_coeffs.to_subtype
  have hF : FiniteDimensional ℚ F :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  let : P.HasCoeffs F := ⟨fun x hx =>
    ⟨⟨x, IntermediateField.subset_adjoin ℚ P.coeffs hx⟩, rfl⟩⟩
  exact ⟨F, hF, P.ModelOfHasCoeffs F, inferInstance, inferInstance, inferInstance,
    ⟨P.tensorModelOfHasCoeffsEquiv F⟩⟩

theorem affineDescent [CharZero K] [Algebra.IsAlgebraic ℚ K] [Algebra.FiniteType K R] :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧
      ∃ (S : CommRingCat.{0}) (f : CommRingCat.of F ⟶ S), f.hom.FiniteType ∧
        ∃ e : Spec (.of R) ≅ pullback (Spec.map f)
          (Spec.map (CommRingCat.ofHom (algebraMap F K))),
          e.hom ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
  obtain ⟨F, hF, S, instS, instA, hS, ⟨e⟩⟩ := finiteTypeModel K R
  refine ⟨F, hF, .of S, CommRingCat.ofHom (algebraMap F S),
    RingHom.finiteType_algebraMap.mpr inferInstance,
    Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op ≪≫
      (pullbackSpecIso F K S).symm ≪≫ pullbackSymmetry _ _, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
    pullbackSymmetry_hom_comp_snd, Iso.symm_hom, pullbackSpecIso_inv_fst']
  change Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  exact e.commutes x

end Q484.Spread
