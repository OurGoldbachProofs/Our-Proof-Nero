import Q484.Spread.Group
import Q484.Spread.Fpqc
import Q484.Spread.MorphismBaseChange

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open CategoryTheory.MonoidalCategory CategoryTheory.Functor

namespace Q484.Spread.Model
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
    (M : Model X Y)

def overIso : Y ≅ (Over.pullback (fieldSpecMap F K)).obj X :=
  Over.isoMk M.iso M.structural

def fromOverIso (t : Y ≅ (Over.pullback (fieldSpecMap F K)).obj X) : Model X Y where
  iso := (Over.forget _).mapIso t
  structural := Over.w t.hom

def squareModel : Model (X ⊗ X) (Y ⊗ Y) :=
  fromOverIso ((M.overIso ⊗ᵢ M.overIso) ≪≫ Monoidal.μIso (Over.pullback (fieldSpecMap F K)) X X)

def unitModel (F K : Type) [Field F] [Field K] [Algebra F K] :
    Model (𝟙_ (Over (Spec (.of F)))) (𝟙_ (Over (Spec (.of K)))) :=
  fromOverIso (Monoidal.εIso (Over.pullback (fieldSpecMap F K)))

theorem squareModel_fst :
    M.squareModel.proj ≫ pullback.fst X.hom X.hom = pullback.fst Y.hom Y.hom ≫ M.proj := by
  change (((M.overIso.hom ⊗ₘ M.overIso.hom).left ≫
    (LaxMonoidal.μ (Over.pullback (fieldSpecMap F K)) X X).left) ≫
    pullback.fst (X ⊗ X).hom (fieldSpecMap F K)) ≫ pullback.fst X.hom X.hom = _
  rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_fst]
  exact Over.tensorHom_left_fst_assoc _ _ M.overIso.hom M.overIso.hom _

theorem squareModel_snd :
    M.squareModel.proj ≫ pullback.snd X.hom X.hom = pullback.snd Y.hom Y.hom ≫ M.proj := by
  change (((M.overIso.hom ⊗ₘ M.overIso.hom).left ≫
    (LaxMonoidal.μ (Over.pullback (fieldSpecMap F K)) X X).left) ≫
    pullback.fst (X ⊗ X).hom (fieldSpecMap F K)) ≫ pullback.snd X.hom X.hom = _
  rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_snd]
  exact Over.tensorHom_left_snd_assoc _ _ M.overIso.hom M.overIso.hom _

theorem unitModel_proj (F K : Type) [Field F] [Field K] [Algebra F K] :
    (unitModel F K).proj = fieldSpecMap F K := by
  have h := (unitModel F K).comm
  change (unitModel F K).proj ≫ 𝟙 _ = 𝟙 _ ≫ fieldSpecMap F K at h
  simpa using h

theorem overIso_map {U : Over (Spec (.of F))} {V : Over (Spec (.of K))}
    (N : Model U V) (a : V ⟶ Y) (b : U ⟶ X)
    (h : a.left ≫ M.proj = N.proj ≫ b.left) :
    N.overIso.hom ≫ (Over.pullback (fieldSpecMap F K)).map b = a ≫ M.overIso.hom := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (N.iso.hom ≫ pullback.lift _ _ _) ≫ pullback.fst X.hom (fieldSpecMap F K) =
      (a.left ≫ M.iso.hom) ≫ pullback.fst X.hom (fieldSpecMap F K)
    rw [Category.assoc, pullback.lift_fst, Category.assoc]
    exact (Category.assoc _ _ _).symm.trans h.symm
  · exact (Over.w (N.overIso.hom ≫ (Over.pullback (fieldSpecMap F K)).map b)).trans
      (Over.w (a ≫ M.overIso.hom)).symm

end
end Q484.Spread.Model
