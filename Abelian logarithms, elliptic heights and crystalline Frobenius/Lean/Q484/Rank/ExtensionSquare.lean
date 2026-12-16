import Q484.Geometry.Universal
import Q484.Geometry.MonHom

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

private theorem groupPullback {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C] [HasPullbacks C] {X Y Z : C} [GrpObj X] [GrpObj Y] [GrpObj Z]
    [IsCommMonObj X] [IsCommMonObj Y] (f : X ⟶ Z) (g : Y ⟶ Z) [IsMonHom f] [IsMonHom g] :
    ∃ (P : C) (_ : GrpObj P) (_ : IsCommMonObj P) (p : P ⟶ X) (q : P ⟶ Y),
      IsMonHom p ∧ IsMonHom q ∧ IsPullback p q f g := by
  let a := Grp.ofHom f
  let b := Grp.ofHom g
  let P := pullback a b
  let p : P.X ⟶ X := (pullback.fst a b).hom.hom
  let q : P.X ⟶ Y := (pullback.snd a b).hom.hom
  have hp : IsMonHom p := by unfold p; infer_instance
  have hq : IsMonHom q := by unfold q; infer_instance
  have h : IsPullback p q f g := (IsPullback.of_hasPullback a b).map (Grp.forget C)
  have hc : IsCommMonObj P.X := by
    apply (isCommMonObj_iff_isMulCommutative P.X).mpr
    intro T
    refine ⟨⟨?_⟩⟩
    intro x y
    apply h.hom_ext <;> rw [MonObj.mul_comp, MonObj.mul_comp, mul_comm]
  exact ⟨P.X, P.grp, hc, p, q, hp, hq, h⟩

variable {K : Type} [Field K] {A B : AbelianVariety K}

theorem extensionSquare (G : VectorExtension A) (f : B.variety ⟶ A.variety) [IsMonHom f] :
    ∃ (P : Over (Spec (.of K))) (_ : GrpObj P) (_ : IsCommMonObj P)
      (p : P ⟶ B.variety) (q : P ⟶ G.total),
      IsMonHom p ∧ IsMonHom q ∧ IsPullback p q f G.projection := by
  have : IsMonHom G.projection := isMonHom_of_additive _ G.additive
  exact groupPullback f G.projection

theorem extensionSquare_properties (G : VectorExtension A) (f : B.variety ⟶ A.variety)
    {P : Over (Spec (.of K))} (p : P ⟶ B.variety) (q : P ⟶ G.total)
    (h : IsPullback p q f G.projection) :
    Smooth p.left ∧ Surjective p.left ∧ LocallyOfFiniteType P.hom ∧ QuasiCompact P.hom ∧
      IsSeparated P.hom := by
  have hs := (h.map (Over.forget _)).flip
  have hsm : Smooth p.left := MorphismProperty.of_isPullback (P := @Smooth) hs G.smooth
  have ho : Surjective p.left := MorphismProperty.of_isPullback (P := @Surjective) hs G.onto
  have hc : QuasiCompact (G.projection.left ≫ A.variety.hom) := by rw [Over.w]; infer_instance
  have he : IsSeparated (G.projection.left ≫ A.variety.hom) := by rw [Over.w]; infer_instance
  have hq : QuasiCompact p.left := MorphismProperty.of_isPullback (P := @QuasiCompact) hs
    (QuasiCompact.of_comp G.projection.left A.variety.hom)
  have hp : IsSeparated p.left := MorphismProperty.of_isPullback (P := @IsSeparated) hs
    (IsSeparated.of_comp (f := G.projection.left) (g := A.variety.hom))
  rw [← Over.w p]
  exact ⟨hsm, ho, inferInstance, inferInstance, inferInstance⟩

end Q484.Rank
