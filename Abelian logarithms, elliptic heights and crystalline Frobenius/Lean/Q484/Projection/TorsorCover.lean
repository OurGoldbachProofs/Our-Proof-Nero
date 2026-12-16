import Q484.Geometry.Universal

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.Projection
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
  {X Y : Over (Spec (.of K))}

theorem affineFlatCover (Z : Scheme.{0}) [CompactSpace Z] :
    ∃ (V : Scheme.{0}) (f : V ⟶ Z), IsAffine V ∧ Flat f ∧ Surjective f := by
  let 𝒰 : Z.OpenCover := Z.affineCover.finiteSubcover
  exact ⟨∐ 𝒰.X, Sigma.desc 𝒰.f, inferInstance, inferInstance, inferInstance⟩

theorem affineLocalLift [IsAffine X.left] (b : X ⟶ A.variety) :
    ∃ (V : Over (Spec (.of K))) (p : V ⟶ X) (s : V ⟶ E.total),
      IsAffine V.left ∧ Flat p.left ∧ Surjective p.left ∧ s ≫ E.projection = p ≫ b := by
  have : QuasiCompact (E.projection.left ≫ A.variety.hom) := by
    rw [Over.w]
    infer_instance
  have := QuasiCompact.of_comp E.projection.left A.variety.hom
  obtain ⟨V, f, hV, hf, hf'⟩ := affineFlatCover (pullback b.left E.projection.left)
  let g := f ≫ pullback.fst b.left E.projection.left
  let t := f ≫ pullback.snd b.left E.projection.left
  have ht : t ≫ E.projection.left = g ≫ b.left := by
    simp only [t, g, Category.assoc, pullback.condition]
  let U := Over.mk (g ≫ X.hom)
  let p : U ⟶ X := Over.homMk g rfl
  let s : U ⟶ E.total := Over.homMk t (by
    rw [← Over.w E.projection, ← Category.assoc, ht, Category.assoc, Over.w b]
    rfl)
  refine ⟨U, p, s, hV, ?_, ?_, Over.OverMorphism.ext ht⟩
  · change Flat (f ≫ pullback.fst b.left E.projection.left)
    infer_instance
  · change Surjective (f ≫ pullback.fst b.left E.projection.left)
    infer_instance

theorem descendLift (p : Y ⟶ X) [EffectiveEpi p.left] (b : X ⟶ A.variety)
    (s : Y ⟶ E.total) (hs : s ≫ E.projection = p ≫ b)
    (hc : ∀ (V : Over (Spec (.of K))) (a d : V ⟶ Y),
      a ≫ p = d ≫ p → a ≫ s = d ≫ s) :
    ∃ t : X ⟶ E.total, t ≫ E.projection = b := by
  have h : ∀ {Z : Scheme.{0}} (a d : Z ⟶ Y.left),
      a ≫ p.left = d ≫ p.left → a ≫ s.left = d ≫ s.left := by
    intro Z a d had
    have hw : d ≫ Y.hom = a ≫ Y.hom := by
      rw [← Over.w p, ← Category.assoc, ← Category.assoc, had]
    let V := Over.mk (a ≫ Y.hom)
    let u : V ⟶ Y := Over.homMk a rfl
    let v : V ⟶ Y := Over.homMk d hw
    exact congrArg (fun t : V ⟶ E.total => t.left) (hc V u v (Over.OverMorphism.ext had))
  let g := EffectiveEpi.desc p.left s.left h
  have hg : p.left ≫ g = s.left := EffectiveEpi.fac _ _ h
  have hw : g ≫ E.total.hom = X.hom := by
    apply (cancel_epi p.left).mp
    rw [← Category.assoc, hg, Over.w s, Over.w p]
  refine ⟨Over.homMk g hw, Over.OverMorphism.ext ?_⟩
  apply (cancel_epi p.left).mp
  change p.left ≫ g ≫ E.projection.left = _
  rw [← Category.assoc, hg]
  exact congrArg (fun u : Y ⟶ A.variety => u.left) hs

end
end Q484.Projection
