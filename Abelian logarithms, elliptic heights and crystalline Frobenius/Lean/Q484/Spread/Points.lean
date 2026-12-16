import Q484.Spread.Point

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Spread
universe u

theorem exists_finite_points {K L : Type u} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] {ι : Type*} [Finite ι] (x : ι → (Spec (.of L) ⟶ X))
    (hx : ∀ i, x i ≫ f = fieldSpecMap K L) (D : IntermediateField K L)
    [FiniteDimensional K D] :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ D ≤ E ∧
      ∃ y : ι → (Spec (.of E) ⟶ X), ∀ i, y i ≫ f = fieldSpecMap K E ∧
        fieldSpecMap E L ≫ y i = x i := by
  choose F hF h using fun i => exists_finite_point f (x i) (hx i)
  choose y hy hz using h
  let E : IntermediateField K L := D ⊔ ⨆ i, F i
  letI : ∀ i, FiniteDimensional K (F i) := hF
  have sub (i : ι) : F i ≤ E := le_sup_of_le_right (le_iSup F i)
  let j (i : ι) := CommRingCat.ofHom (IntermediateField.inclusion (sub i)).toRingHom
  refine ⟨E, inferInstance, le_sup_left, fun i => Spec.map (j i) ≫ y i, fun i => ?_⟩
  constructor
  · rw [Category.assoc, (show y i ≫ f = fieldSpecMap K (F i) from hy i)]
    unfold fieldSpecMap
    rw [← Spec.map_comp]
    rfl
  · rw [← Category.assoc]
    unfold fieldSpecMap
    rw [← Spec.map_comp]
    exact hz i

end Q484.Spread
