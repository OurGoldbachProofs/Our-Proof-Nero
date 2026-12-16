import Q484.Curve.ModelInclusion
import Q484.Curve.FieldProjectionDescent

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]
  [IsAlgClosed F] [Algebra.IsAlgebraic k F]

theorem fieldPointFixed (B : AbelianVariety k) (x : B.pointsOver F)
    (hx : ∀ σ : F ≃ₐ[k] F, σ • x = x) : ∃ y : B.points, B.extend F y = x := by
  let p := fieldSpecMap k F
  have h : Flat p ∧ Surjective p := by
    apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap k F))).mpr
    change (algebraMap k F).FaithfullyFlat
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  obtain ⟨_,_⟩ := h
  have : EffectiveEpi p := by infer_instance
  have : GeometricallyReduced p := field_geometrically_reduced (F := k) F
  have : AlgebraicGeometry.IsReduced (pullback p p : Scheme) := by infer_instance
  have hw : x.toMul.left ≫ B.variety.hom = p := Over.w x.toMul
  have he : pullback.fst p p ≫ x.toMul.left = pullback.snd p p ≫ x.toMul.left := by
    refine reduced_field_test _ _ B.variety.hom ?_ ?_
    · rw [Category.assoc,Category.assoc,hw,pullback.condition]
    · intro L _ t
      obtain ⟨σ,hσ⟩ := fieldEmbeddingsConjugate (F := k)
        (t ≫ pullback.fst p p) (t ≫ pullback.snd p p)
        (by change (_ ≫ _) ≫ p = (_ ≫ _) ≫ p
            rw [Category.assoc,Category.assoc,pullback.condition])
      have hs : (galoisArrow σ).left ≫ x.toMul.left = x.toMul.left :=
        congrArg (fun z : B.pointsOver F => z.toMul.left) (hx σ)
      rw [← Category.assoc,← Category.assoc t (pullback.snd p p),← hσ,
        Category.assoc _ (galoisArrow σ).left,hs]
  obtain ⟨g,hg,_⟩ := descend_effective p x.toMul.left he
  have hbase : g ≫ B.variety.hom = 𝟙 _ := by
    apply (cancel_epi p).mp
    rw [← Category.assoc,hg,hw,Category.comp_id]
  refine ⟨Additive.ofMul (Over.homMk g hbase),?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact hg

theorem modelInclusion_mem_iff (A : AbelianVariety F) (B : AbelianVariety k)
    (e : A.variety ≅ ambientBase B.variety F) [IsMonHom e.hom] (x : A.points) :
    letI := modelAction A B e
    x ∈ (modelInclusion A B e).range ↔ ∀ σ : F ≃ₐ[k] F, σ • x = x := by
  letI := modelAction A B e
  let b := modelPointEquiv A B e
  constructor
  · rintro ⟨y,rfl⟩ σ
    change b.symm (σ • b (modelInclusion A B e y)) = _
    apply b.injective
    rw [AddEquiv.apply_symm_apply]
    apply Additive.toMul.injective
    change galoisArrow σ ≫ (b (modelInclusion A B e y)).toMul = _
    unfold b
    rw [modelInclusion_apply,← Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    exact Over.w (galoisArrow σ)
  · intro hx
    have hb (σ : F ≃ₐ[k] F) : σ • b x = b x := by
      have h : b.symm (σ • b x) = x := hx σ

      exact (b.apply_symm_apply _).symm.trans (congrArg b h)
    obtain ⟨y,hy⟩ := fieldPointFixed B (b x) hb
    refine ⟨y,b.injective ?_⟩
    change b (b.symm (B.extend F y)) = b x
    rw [AddEquiv.apply_symm_apply,hy]

end Q484.Curve
