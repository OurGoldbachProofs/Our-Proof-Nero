import Q484.Rank.RationalPower

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits Q484.Geometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

variable (A P : AbelianVariety ℚ) (K : Type) [Field K] [Algebra ℚ K]
  {I : Type} [DecidableEq I] (π : I → (P.variety ⟶ A.variety))
  [∀ i, IsMonHom (π i)]
  (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))

/-- Insert a rational factor using the identity section in all other slots. -/
noncomputable def rationalInclusion (j : I) : A.variety ⟶ P.variety :=
  Fan.IsLimit.lift h (fun i => if j = i then 𝟙 A.variety else 1)

theorem rationalInclusion_proj (j i : I) :
    rationalInclusion A P π h j ≫ π i = if j = i then 𝟙 A.variety else 1 :=
  Fan.IsLimit.fac h (fun k => if j = k then 𝟙 A.variety else 1) i

instance rationalInclusion_isMonHom (j : I) :
    IsMonHom (rationalInclusion A P π h j) := by
  have hp (i : I) : IsMonHom (rationalInclusion A P π h j ≫ π i) := by
    rw [rationalInclusion_proj]
    split
    · infer_instance
    · rw [CategoryTheory.Hom.one_def]
      infer_instance
  constructor
  · apply Fan.IsLimit.hom_ext h
    intro i
    change (_ ≫ _) ≫ π i = _ ≫ π i
    rw [Category.assoc, IsMonHom.one_hom (π i)]
    exact IsMonHom.one_hom (rationalInclusion A P π h j ≫ π i)
  · apply Fan.IsLimit.hom_ext h
    intro i
    change (_ ≫ _) ≫ π i = (_ ≫ _) ≫ π i
    rw [Category.assoc, Category.assoc, IsMonHom.mul_hom (π i),
      tensorHom_comp_tensorHom_assoc]
    exact IsMonHom.mul_hom (rationalInclusion A P π h j ≫ π i)

theorem powerEquiv_rationalInclusion (j : I) (x : A.pointsOver K) :
    powerEquiv A P K π h (mapFieldPoints (rationalInclusion A P π h j) x) =
      (fun i => if j = i then x else 0) := by
  funext i
  change Additive.ofMul ((x.toMul ≫ rationalInclusion A P π h j) ≫ π i) = _
  rw [Category.assoc, rationalInclusion_proj]
  by_cases hij : j = i
  · rw [ite_eq_left hij, ite_eq_left hij, Category.comp_id]
    rfl
  · rw [ite_eq_right hij, ite_eq_right hij, MonObj.comp_one]
    rfl

end Q484.Rank
