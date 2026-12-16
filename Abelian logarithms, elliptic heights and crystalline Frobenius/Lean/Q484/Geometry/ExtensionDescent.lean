import Q484.Geometry.Universal

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry.VectorExtension

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)

theorem projection_effectiveEpi : EffectiveEpi E.projection.left := by
  have : QuasiCompact (E.projection.left ≫ A.variety.hom) := by
    rw [Over.w]
    infer_instance
  have := QuasiCompact.of_comp E.projection.left A.variety.hom
  infer_instance

/-- The test-scheme condition makes the underlying map descend along the
fpqc projection. Epimorphy then gives compatibility with the base. -/
theorem descend_projection {Y : Over (Spec (.of K))} (f : E.total ⟶ Y)
    (hc : ∀ (T : Over (Spec (.of K))) (a b : T ⟶ E.total),
      a ≫ E.projection = b ≫ E.projection → a ≫ f = b ≫ f) :
    ∃ g : A.variety ⟶ Y, E.projection ≫ g = f := by
  have := E.projection_effectiveEpi
  have h : ∀ {W : Scheme.{0}} (a b : W ⟶ E.total.left),
      a ≫ E.projection.left = b ≫ E.projection.left → a ≫ f.left = b ≫ f.left := by
    intro W a b hab
    have hw : b ≫ E.total.hom = a ≫ E.total.hom := by
      rw [← Over.w E.projection, ← Category.assoc, ← Category.assoc, hab]
    let T := Over.mk (a ≫ E.total.hom)
    let u : T ⟶ E.total := Over.homMk a rfl
    let v : T ⟶ E.total := Over.homMk b hw
    exact congrArg (fun t : T ⟶ Y => t.left) (hc T u v (Over.OverMorphism.ext hab))
  let g := EffectiveEpi.desc E.projection.left f.left h
  have hg : E.projection.left ≫ g = f.left := EffectiveEpi.fac _ _ h
  have hw : g ≫ Y.hom = A.variety.hom := by
    apply (cancel_epi E.projection.left).mp
    rw [← Category.assoc, hg, Over.w f, Over.w E.projection]
  exact ⟨Over.homMk g hw, Over.OverMorphism.ext hg⟩

theorem projection_cancel {Y : Over (Spec (.of K))} (f g : A.variety ⟶ Y)
    (h : E.projection ≫ f = E.projection ≫ g) : f = g := by
  have := E.projection_effectiveEpi
  apply Over.OverMorphism.ext
  apply (cancel_epi E.projection.left).mp
  exact congrArg (fun t : E.total ⟶ Y => t.left) h

end Q484.Geometry.VectorExtension
