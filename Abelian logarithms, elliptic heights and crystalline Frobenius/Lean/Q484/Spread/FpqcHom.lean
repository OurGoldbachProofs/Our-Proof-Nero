import Q484.Rank.BaseDescent
import Q484.Spread.Group
import Q484.Spread.LawModel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
namespace Q484.Spread
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {X Y : Over (Spec (.of F))} {V W : Over (Spec (.of K))}

theorem Model.fpqcHom (M : Model X V) (N : Model Y W) (f : V ⟶ W)
    (h : pullback.fst M.proj M.proj ≫ f.left ≫ N.proj =
      pullback.snd M.proj M.proj ≫ f.left ≫ N.proj) :
    ∃! g : X ⟶ Y, M.proj ≫ g.left = f.left ≫ N.proj := by
  obtain ⟨⟨hs, hf⟩, hq⟩ := M.proj_fpqc
  have : EffectiveEpi M.proj := by infer_instance
  obtain ⟨g, hg, hu⟩ := Q484.Rank.descend_effective M.proj (f.left ≫ N.proj) h
  have hw : g ≫ Y.hom = X.hom := by
    rw [← cancel_epi M.proj, ← Category.assoc, hg, Category.assoc, N.comm,
      ← Category.assoc, Over.w, M.comm]
  refine ⟨Over.homMk g hw, hg, ?_⟩
  intro b hb
  exact Over.OverMorphism.ext (hu b.left hb)

theorem fpqcHom (K : Type) {F : Type} [Field K] [Field F] [Algebra F K]
    {X Y : Over (Spec (.of F))} (f : baseChange K X ⟶ baseChange K Y)
    (h : pullback.fst (baseChangeModel K X).proj (baseChangeModel K X).proj ≫
        f.left ≫ (baseChangeModel K Y).proj =
      pullback.snd (baseChangeModel K X).proj (baseChangeModel K X).proj ≫
        f.left ≫ (baseChangeModel K Y).proj) :
    ∃! g : X ⟶ Y, (Over.pullback (fieldSpecMap F K)).map g = f := by
  obtain ⟨g, hg, _⟩ := (baseChangeModel K X).fpqcHom (baseChangeModel K Y) f h
  have he : (Over.pullback (fieldSpecMap F K)).map g = f := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · have hx : (baseChangeModel K X).proj = pullback.fst X.hom (fieldSpecMap F K) :=
        Category.id_comp _
      have hy : (baseChangeModel K Y).proj = pullback.fst Y.hom (fieldSpecMap F K) :=
        Category.id_comp _
      rw [hx, hy] at hg
      refine Eq.trans ?_ hg
      exact pullback.lift_fst _ _ _
    · exact (Over.w ((Over.pullback (fieldSpecMap F K)).map g)).trans (Over.w f).symm
  refine ⟨g, he, ?_⟩
  intro b hb
  exact Model.field_pullback_injective (K := K) X (hb.trans he.symm)

end Q484.Spread
