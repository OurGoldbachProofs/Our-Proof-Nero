import Q484.Spread.Glue

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Spread.CoverModel
open Q484.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K E : Type} [Field K] [Field E] [Algebra E K]
  {X : Scheme.{0}} {f : X ⟶ Spec (.of K)} {U : X.OpenCover} (C : CoverModel f U E)

def structuralMap : C.glue.glued ⟶ Spec (.of E) := by
  fapply Multicoequalizer.desc
  · exact fun i => (C.obj (.inl i)).hom
  rintro ⟨i,j⟩
  change C.first i j ≫ (C.obj (.inl i)).hom =
    (C.transition i j ≫ C.first j i) ≫ (C.obj (.inl j)).hom
  rw [C.transition_first]
  exact (Over.w (C.arrow (i,j,false))).trans (Over.w (C.arrow (i,j,true))).symm

@[reassoc] theorem structuralMap_patch (i : U.I₀) :
    C.glue.ι i ≫ C.structuralMap = (C.obj (.inl i)).hom :=
  Multicoequalizer.π_desc _ _ _ _ _

theorem patch_compatibility (i j : U.I₀) :
    pullback.fst (U.f i) (U.f j) ≫ C.proj i ≫ C.glue.ι i =
      pullback.snd _ _ ≫ C.proj j ≫ C.glue.ι j := by
  have h : C.transition i j ≫ C.first j i ≫ C.glue.ι j =
      C.first i j ≫ C.glue.ι i := C.glue.glue_condition i j
  rw [C.transition_first_assoc] at h
  rw [← C.proj_first_assoc, ← C.proj_second_assoc, h]

def gluedProj : X ⟶ C.glue.glued :=
  U.glueMorphisms (fun i => C.proj i ≫ C.glue.ι i) C.patch_compatibility

@[reassoc] theorem gluedProj_patch (i : U.I₀) :
    U.f i ≫ C.gluedProj = C.proj i ≫ C.glue.ι i :=
  U.ι_glueMorphisms _ _ i

theorem patch_square (i : U.I₀) :
    IsPullback (C.proj i) (U.f i) (C.glue.ι i) C.gluedProj := by
  apply IsOpenImmersion.isPullback _ _ _ _ (C.gluedProj_patch i)
  ext x
  change C.gluedProj x ∈ Set.range (C.glue.ι i) ↔ x ∈ Set.range (U.f i)
  constructor
  · obtain ⟨j, y, rfl⟩ := U.exists_eq x
    rintro ⟨z,hz⟩
    rw [← Scheme.Hom.comp_apply, C.gluedProj_patch, Scheme.Hom.comp_apply] at hz
    obtain ⟨w, hw, _⟩ := (C.glue.ι_eq_iff j i (C.proj j y) z).mp hz.symm
    change C.first j i w = C.proj j y at hw
    obtain ⟨t,ht,_⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := C.proj j) (g := C.first j i) y w hw.symm
    let a := (C.first_square j i).isoPullback.inv t
    have ha : pullback.fst (U.f j) (U.f i) a = y := by
      unfold a
      rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, ht]
    refine ⟨pullback.snd (U.f j) (U.f i) a, ?_⟩
    change (pullback.snd (U.f j) (U.f i) ≫ U.f i) a = U.f j y
    rw [← pullback.condition, Scheme.Hom.comp_apply, ha]
  · rintro ⟨y,rfl⟩
    refine ⟨C.proj i y, ?_⟩
    change (C.proj i ≫ C.glue.ι i) y = (U.f i ≫ C.gluedProj) y
    rw [C.gluedProj_patch]

theorem glued_cartesian :
    IsPullback C.gluedProj f C.structuralMap (fieldSpecMap E K) := by
  apply Scheme.isPullback_of_openCover _ _ _ _ C.glue.openCover
  intro i
  change IsPullback (pullback.snd C.gluedProj (C.glue.ι i))
    (pullback.fst _ _ ≫ f) (C.glue.ι i ≫ C.structuralMap) (fieldSpecMap E K)
  rw [C.structuralMap_patch i]
  have h : IsPullback (C.proj i) (U.f i ≫ f) (C.obj (.inl i)).hom (fieldSpecMap E K) :=
    (C.model (.inl i)).cartesian
  exact h.of_iso (C.patch_square i).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

def gluedModel : Model (Over.mk C.structuralMap) (Over.mk f) where
  iso := C.glued_cartesian.isoPullback
  structural := C.glued_cartesian.isoPullback_hom_snd

end
end Q484.Spread.CoverModel
