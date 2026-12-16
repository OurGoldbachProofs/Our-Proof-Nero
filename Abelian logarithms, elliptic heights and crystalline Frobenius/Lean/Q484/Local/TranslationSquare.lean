import Q484.Local.DualNaturality
import Q484.Local.GroupDerivative
import Q484.Local.ChartRestriction

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
noncomputable section
attribute [local instance] chartAlgebra

variable {K : Type*} [NormedField K] {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    {A : Over (Spec (.of K))} [GrpObj A] {e d : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (D : RegularChart A d σ)
    (hC : IsAffineOpen C.U) (hD : IsAffineOpen D.U)

theorem pointTranslation_test {T : Over (Spec (.of K))} (x : T ⟶ A)
    (y : schemePoints A (fieldSource K)) :
    x ≫ pointTranslation y =
      (Over.homMk T.hom (Category.comp_id _) ≫ y.toMul) * x := by
  let p : A ⟶ fieldSource K := Over.homMk A.hom (Category.comp_id _)
  have h : x ≫ p = Over.homMk T.hom (Category.comp_id _) := by
    apply Over.OverMorphism.ext
    exact Over.w x
  change x ≫ ((p ≫ y.toMul) * 𝟙 A) = _
  rw [MonObj.comp_mul, ← Category.assoc, h, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem translationSquare (y : schemePoints A (fieldSource K))
    (h : C.U ≤ (pointTranslation y).left ⁻¹ᵁ D.U) (t : dualFieldSource K ⟶ A) :
    dualChartPull (chartRestriction C D (pointTranslation y) h) ≫
      dualTranslate (affineChartPoint D hD) t =
      dualTranslate (affineChartPoint C hC) t ≫ pointTranslation y := by
  have base : chartPull (chartRestriction C D (pointTranslation y) h) ≫
      affineChartPoint D hD = affineChartPoint C hC ≫ pointTranslation y := by
    apply Over.OverMorphism.ext
    exact IsAffineOpen.SpecMap_appLE_fromSpec (pointTranslation y).left hD hC h
  rw [dualTranslate_natural, base, pointTranslation_test, dualTranslate_left,
    pointTranslation_test, ← Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem translationIntertwines (y : schemePoints A (fieldSource K))
    (h : C.U ≤ (pointTranslation y).left ⁻¹ᵁ D.U) (t : dualFieldSource K ⟶ A)
    (F : Γ(A.left, C.U) →ₐ[K] DualNumber Γ(A.left, C.U))
    (G : Γ(A.left, D.U) →ₐ[K] DualNumber Γ(A.left, D.U))
    (hf : Spec.map (CommRingCat.ofHom F.toRingHom) ≫ hC.fromSpec =
      (dualTranslate (affineChartPoint C hC) t).left)
    (hg : Spec.map (CommRingCat.ofHom G.toRingHom) ≫ hD.fromSpec =
      (dualTranslate (affineChartPoint D hD) t).left)
    (a : Γ(A.left, D.U)) :
    chartRestriction C D (pointTranslation y) h (G a).snd =
      (F (chartRestriction C D (pointTranslation y) h a)).snd := by
  let φ := chartRestriction C D (pointTranslation y) h
  have base : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hD.fromSpec =
      hC.fromSpec ≫ (pointTranslation y).left :=
    IsAffineOpen.SpecMap_appLE_fromSpec (pointTranslation y).left hD hC h
  have heq : CommRingCat.ofHom G.toRingHom ≫ CommRingCat.ofHom (dualChartMap φ) =
      CommRingCat.ofHom φ.toRingHom ≫ CommRingCat.ofHom F.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono hD.fromSpec).mp
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, hg, Category.assoc,
      base, ← Category.assoc, hf]
    exact congrArg (fun z => Over.Hom.left z) (translationSquare C D hC hD y h t)
  exact congrArg (fun ψ : Γ(A.left, D.U) ⟶ CommRingCat.of (DualNumber Γ(A.left, C.U)) =>
    (ψ a).snd) heq

end
end Q484.Local

