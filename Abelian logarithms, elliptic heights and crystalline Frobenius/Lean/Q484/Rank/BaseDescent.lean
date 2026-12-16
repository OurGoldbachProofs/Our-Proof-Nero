import Q484.Rank.BaseSupport

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits

theorem descend_effective {X Y Z : Scheme} (p : X ⟶ Y) [EffectiveEpi p]
    (f : X ⟶ Z) (h : pullback.fst p p ≫ f = pullback.snd p p ≫ f) :
    ∃! g : Y ⟶ Z, p ≫ g = f := by
  have hc : ∀ {W : Scheme} (a b : W ⟶ X), a ≫ p = b ≫ p → a ≫ f = b ≫ f := by
    intro W a b hab
    have he := congrArg (fun u => pullback.lift a b hab ≫ u) h
    simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using he
  refine ⟨EffectiveEpi.desc p f hc, EffectiveEpi.fac p f hc, ?_⟩
  intro g hg
  exact (cancel_epi p).mp (hg.trans (EffectiveEpi.fac p f hc).symm)

variable (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]

theorem base_effective_epi :
    EffectiveEpi (pullback.fst A.variety.hom (fieldSpecMap ℚ K)) := by
  have h : Flat (fieldSpecMap ℚ K) ∧ Surjective (fieldSpecMap ℚ K) := by
    apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap ℚ K))).mpr
    change (algebraMap ℚ K).FaithfullyFlat
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  obtain ⟨_, _⟩ := h
  infer_instance

theorem base_descent
    (f : pullback A.variety.hom (fieldSpecMap ℚ K) ⟶ A.variety.left)
    (h : let p := pullback.fst A.variety.hom (fieldSpecMap ℚ K)
         pullback.fst p p ≫ f = pullback.snd p p ≫ f) :
    ∃! g : A.variety.left ⟶ A.variety.left,
      pullback.fst A.variety.hom (fieldSpecMap ℚ K) ≫ g = f := by
  have := base_effective_epi A K
  exact descend_effective _ f h

theorem base_descent_over
    (f : pullback A.variety.hom (fieldSpecMap ℚ K) ⟶ A.variety.left)
    (h : let p := pullback.fst A.variety.hom (fieldSpecMap ℚ K)
         pullback.fst p p ≫ f = pullback.snd p p ≫ f)
    (hw : f ≫ A.variety.hom = pullback.fst A.variety.hom (fieldSpecMap ℚ K) ≫ A.variety.hom) :
    ∃! g : A.variety ⟶ A.variety,
      pullback.fst A.variety.hom (fieldSpecMap ℚ K) ≫ g.left = f := by
  have := base_effective_epi A K
  obtain ⟨g, hg, hu⟩ := base_descent A K f h
  have w : g ≫ A.variety.hom = A.variety.hom := by
    apply (cancel_epi (pullback.fst A.variety.hom (fieldSpecMap ℚ K))).mp
    rw [← Category.assoc, hg, hw]
  refine ⟨Over.homMk g w, hg, ?_⟩
  intro t ht
  exact Over.OverMorphism.ext (hu t.left ht)

end Q484.Rank
