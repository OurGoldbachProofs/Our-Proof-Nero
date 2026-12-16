import Q484.Geometry.Statement
import Q484.Local.TangentPoint

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

theorem tangentFan (A P : AbelianVariety ℚ)
    {I : Type} (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))
    (v : I → lieSpace A.variety A.origin) :
    ∃ w : Spec (.of (DualNumber ℚ)) ⟶ P.variety.left,
      w ≫ P.variety.hom = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom ℚ ℚ)) ∧
      dualZeroSection ℚ ≫ w = P.origin.left ∧ ∀ i, w ≫ (π i).left = tangentPoint (v i) := by
  let T := Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom ℚ ℚ)))
  let z : fieldSource ℚ ⟶ T := Over.homMk (dualZeroSection ℚ) (by
    change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom ℚ ℚ)) = 𝟙 (Spec (.of ℚ))
    rw [← Spec.map_comp, ← Spec.map_id]
    rfl)
  let u : I → (T ⟶ A.variety) := fun i =>
    Over.homMk (tangentPoint (v i)) (tangentPoint_base (v i))
  let w : T ⟶ P.variety := Fan.IsLimit.lift h u
  have hw : ∀ i, w ≫ π i = u i := fun i => Fan.IsLimit.fac h u i
  have hz : z ≫ w = P.origin := by
    apply Fan.IsLimit.hom_ext h
    intro i
    change (z ≫ w) ≫ π i = P.origin ≫ π i
    rw [Category.assoc, hw, show P.origin ≫ π i = A.origin from
      MonObj.one_comp (X := fieldSource ℚ) (π i)]
    apply Over.OverMorphism.ext
    exact tangentPoint_zero (v i)
  exact ⟨w.left, Over.w w, congrArg (fun f : fieldSource ℚ ⟶ P.variety => f.left) hz,
    fun i => congrArg (fun f : T ⟶ A.variety => f.left) (hw i)⟩

end Q484.Rank

