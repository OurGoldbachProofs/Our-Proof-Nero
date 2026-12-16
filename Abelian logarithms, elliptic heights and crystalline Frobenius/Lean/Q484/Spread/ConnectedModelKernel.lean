import Q484.Geometry.UniversalKernel
import Q484.Spread.Model

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open AlgebraicGeometry.AffineSpace

namespace Q484.Spread
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ)

def kernelTestProjection : (kernelTest K n).left ⟶ (kernelTest F n).left :=
  (SpecIso (Fin n) (.of K)).inv ≫ AffineSpace.map (Fin n) (fieldSpecMap F K) ≫
    (SpecIso (Fin n) (.of F)).hom

theorem kernelTestProjection_cartesian :
    IsPullback (kernelTestProjection F K n) (kernelTest K n).hom (kernelTest F n).hom
      (fieldSpecMap F K) := by
  refine (isPullback_map (n := Fin n) (fieldSpecMap F K)).of_iso'
    (SpecIso (Fin n) (.of K)).symm (SpecIso (Fin n) (.of F)).symm
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [kernelTestProjection, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  · rw [Iso.symm_hom, SpecIso_inv_over, Iso.refl_hom, Category.comp_id]
    rfl
  · rw [Iso.symm_hom, SpecIso_inv_over, Iso.refl_hom, Category.comp_id]
    rfl
  · simp

def kernelTestModel : Model (kernelTest F n) (kernelTest K n) where
  iso := (kernelTestProjection_cartesian F K n).isoPullback
  structural := (kernelTestProjection_cartesian F K n).isoPullback_hom_snd

theorem kernelTestModel_proj :
    (kernelTestModel F K n).proj = kernelTestProjection F K n :=
  (kernelTestProjection_cartesian F K n).isoPullback_hom_fst

theorem kernelTestModel_vars (i : Fin n) :
    (kernelTestModel F K n).proj.appTop (kernelVars F n i) = kernelVars K n i := by
  rw [kernelTestModel_proj]
  have h : kernelTestProjection F K n ≫ (SpecIso (Fin n) (.of F)).inv =
      (SpecIso (Fin n) (.of K)).inv ≫ AffineSpace.map (Fin n) (fieldSpecMap F K) := by
    simp only [kernelTestProjection, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hv := congrArg Scheme.Hom.appTop h
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hv
  have he := ConcreteCategory.congr_hom hv (coord (Spec (.of F)) i)
  simp only [CommRingCat.comp_apply, map_appTop_coord] at he
  unfold kernelVars
  rw [← SpecIso_inv_appTop_coord (.of F) i, ← SpecIso_inv_appTop_coord (.of K) i]
  exact he

end
end Q484.Spread
