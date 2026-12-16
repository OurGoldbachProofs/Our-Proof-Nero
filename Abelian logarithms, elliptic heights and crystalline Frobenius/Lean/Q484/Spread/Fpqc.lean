import Q484.Spread.Model

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q484.Spread.Model
open Q484.Geometry

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {X U : Over (Spec (.of F))} {Y V : Over (Spec (.of K))}
  (M : Model X Y)

theorem cartesian : IsPullback M.proj Y.hom X.hom (fieldSpecMap F K) :=
  IsPullback.of_iso_pullback ⟨M.comm⟩ M.iso rfl M.structural

theorem field_fpqc (F K : Type) [Field F] [Field K] [Algebra F K] :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (fieldSpecMap F K) := by
  have h : Flat (fieldSpecMap F K) ∧ Surjective (fieldSpecMap F K) := by
    apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap F K))).mpr
    change (algebraMap F K).FaithfullyFlat
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  exact ⟨⟨h.2, h.1⟩, inferInstance⟩

include M in
theorem descend (P : MorphismProperty Scheme)
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (h : P Y.hom) : P X.hom :=
  MorphismProperty.of_isPullback_of_descendsAlong (P := P)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) M.cartesian.flip (field_fpqc F K) h

include M in
theorem smooth [Smooth Y.hom] : Smooth X.hom := M.descend @Smooth inferInstance

theorem proj_fpqc :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) M.proj := by
  obtain ⟨⟨hs, hf⟩, hq⟩ := field_fpqc F K
  exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) M.cartesian.flip hs,
    MorphismProperty.of_isPullback (P := @Flat) M.cartesian.flip hf⟩,
    MorphismProperty.of_isPullback (P := @QuasiCompact) M.cartesian.flip hq⟩

theorem cartesian_map (N : Model U V) (f : X ⟶ U) (g : Y ⟶ V)
    (h : g.left ≫ N.proj = M.proj ≫ f.left) :
    IsPullback g.left M.proj N.proj f.left := by
  apply IsPullback.of_right _ h N.cartesian.flip
  rw [Over.w, Over.w]
  exact M.cartesian.flip

theorem descend_map (N : Model U V) (f : X ⟶ U) (g : Y ⟶ V)
    (h : g.left ≫ N.proj = M.proj ≫ f.left)
    (P : MorphismProperty Scheme)
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (hg : P g.left) : P f.left :=
  MorphismProperty.of_isPullback_of_descendsAlong (P := P)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (M.cartesian_map N f g h) N.proj_fpqc hg

end Q484.Spread.Model
