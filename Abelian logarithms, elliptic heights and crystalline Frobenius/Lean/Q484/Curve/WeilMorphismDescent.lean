import Q484.Rank.BaseFieldTest
import Q484.Rank.BaseEmbeddings
import Q484.Rank.BaseGalois
import Q484.Rank.DoubleReduced
import Q484.Rank.PowerBaseObject

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ

set_option backward.isDefEq.respectTransparency false in
private theorem weil_invariant_fields (W E : AbelianVariety ℚ)
    (u : ambientBase W.variety Ω ⟶ ambientBase E.variety Ω)
    (equivariant : ∀ σ : Ω ≃ₐ[ℚ] Ω,
      baseGaloisMap W Ω σ ≫ u.left = u.left ≫ baseGaloisMap E Ω σ)
    {L : Type} [Field L]
    (a b : Spec (.of L) ⟶ pullback W.variety.hom (fieldSpecMap ℚ Ω))
    (hab : a ≫ pullback.fst W.variety.hom (fieldSpecMap ℚ Ω) =
      b ≫ pullback.fst W.variety.hom (fieldSpecMap ℚ Ω)) :
    a ≫ u.left ≫ pullback.fst E.variety.hom (fieldSpecMap ℚ Ω) =
      b ≫ u.left ≫ pullback.fst E.variety.hom (fieldSpecMap ℚ Ω) := by
  obtain ⟨σ, hσ⟩ := base_embeddings_conjugate
    (a ≫ pullback.snd W.variety.hom (fieldSpecMap ℚ Ω))
    (b ≫ pullback.snd W.variety.hom (fieldSpecMap ℚ Ω))
  have he : a ≫ baseGaloisMap W Ω σ⁻¹ = b := by
    apply pullback.hom_ext
    · rw [Category.assoc, baseGaloisMap, pullback.lift_fst]
      exact hab
    · rw [Category.assoc, baseGaloisMap, pullback.lift_snd, inv_inv, ← Category.assoc]
      exact hσ
  rw [← he, Category.assoc, ← Category.assoc (baseGaloisMap W Ω σ⁻¹),
    equivariant, Category.assoc, baseGaloisMap, pullback.lift_fst]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
theorem weil_morphism_descent (W E : AbelianVariety ℚ)
    (u : ambientBase W.variety Ω ⟶ ambientBase E.variety Ω)
    (equivariant : ∀ σ : Ω ≃ₐ[ℚ] Ω,
      baseGaloisMap W Ω σ ≫ u.left = u.left ≫ baseGaloisMap E Ω σ) :
    ∃ f : W.variety ⟶ E.variety, (Over.pullback (fieldSpecMap ℚ Ω)).map f = u := by
  let p := pullback.fst W.variety.hom (fieldSpecMap ℚ Ω)
  let v := u.left ≫ pullback.fst E.variety.hom (fieldSpecMap ℚ Ω)
  have hw : v ≫ E.variety.hom = p ≫ W.variety.hom := by
    have h : u.left ≫ pullback.snd E.variety.hom (fieldSpecMap ℚ Ω) =
        pullback.snd W.variety.hom (fieldSpecMap ℚ Ω) := Over.w u
    unfold v p
    rw [Category.assoc, pullback.condition, ← Category.assoc, h, pullback.condition]
  have : EffectiveEpi p := base_effective_epi W Ω
  have : AlgebraicGeometry.IsReduced (pullback p p : Scheme) := doubleBase_reduced W Ω
  have he : pullback.fst p p ≫ v = pullback.snd p p ≫ v := by
    refine reduced_field_test _ _ E.variety.hom ?_ ?_
    · rw [Category.assoc (pullback.fst p p) v, Category.assoc (pullback.snd p p) v,
        hw, ← Category.assoc (pullback.fst p p) p, pullback.condition, Category.assoc]
    · intro L _ x
      rw [← Category.assoc x (pullback.fst p p) v, ← Category.assoc x (pullback.snd p p) v]
      refine weil_invariant_fields W E u equivariant (x ≫ pullback.fst p p)
        (x ≫ pullback.snd p p) ?_
      rw [Category.assoc x (pullback.fst p p) p, Category.assoc x (pullback.snd p p) p,
        pullback.condition]
  obtain ⟨g, hg, _⟩ := descend_effective p v he
  have h : g ≫ E.variety.hom = W.variety.hom := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, hg, hw]
  refine ⟨Over.homMk g h, ?_⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans hg
  · exact (pullback.lift_snd _ _ _).trans (Over.w u).symm

end
end Q484.Curve
