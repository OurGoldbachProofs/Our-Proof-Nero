import Q484.Geometry.Isogeny

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Rank
open Q484.Geometry

variable {K : Type} [Field K] (C D : AbelianVariety K)
    (f : C.variety ⟶ D.variety) [IsMonHom f]

noncomputable def mapPoints : C.points →+ D.points where
  toFun x := Additive.ofMul (x.toMul ≫ f)
  map_zero' := congrArg Additive.ofMul (MonObj.one_comp (X := fieldSource K) f)
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul f)

variable [IsAlgClosed K]

theorem mapPoints_surjective [IsFinite f.left] [Surjective f.left] :
    Function.Surjective (mapPoints C D f) := by
  intro y
  obtain ⟨q, hq⟩ := lift_geometric_point f.left y.toMul.left
  have hw : q ≫ C.variety.hom = 𝟙 _ := by
    rw [← Over.w f, ← Category.assoc, hq]
    exact Over.w y.toMul
  refine ⟨Additive.ofMul (Over.homMk q hw), ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact hq

theorem mapPoints_finite_ker [IsFinite f.left] :
    Finite (mapPoints C D f).ker := by
  let y := (0 : D.points).toMul.left (IsLocalRing.closedPoint K)
  let _ : Finite (f.left ⁻¹' {y}) := (f.left.finite_preimage_singleton y).to_subtype
  let ev : (mapPoints C D f).ker → f.left ⁻¹' {y} :=
    fun x => ⟨x.val.toMul.left (IsLocalRing.closedPoint K), by
      have h : mapPoints C D f x.val = 0 := x.property
      exact congrArg (fun z : D.points => z.toMul.left (IsLocalRing.closedPoint K)) h⟩
  apply Finite.of_injective ev
  intro x z h
  apply Subtype.ext
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact ext_of_apply_closedPoint_eq C.variety.hom (Over.w x.val.toMul)
    (Over.w z.val.toMul) (congrArg Subtype.val h)

end Q484.Rank
