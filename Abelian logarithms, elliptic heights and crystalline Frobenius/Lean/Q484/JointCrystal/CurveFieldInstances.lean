import Q484.Upper.Tower
import Q484.JointCrystal.CurveFieldPool

namespace Q484.JointCrystal
open Q484.Upper

/-- Supply exactly the field instances required by CurveNodeModels.of_columns.
The same enumeration of each Galois group is shared by all its arguments. -/
theorem withCurveFields {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    (M : ℕ → IntermediateField K L)
    (hM : ∀ t, FiniteDimensional K (M t)) (hn : ∀ t, Normal K (M t))
    {P : Prop}
    (build : ∀ [∀ r, NumberField (M r)] [∀ r, IsScalarTower ℚ K (M r)]
      [∀ r, FiniteDimensional K (M r)] [∀ r, IsGalois K (M r)]
      [∀ r, Fintype (M r ≃ₐ[K] M r)], P) : P := by
  letI : ∀ t, FiniteDimensional K (M t) := hM
  letI : ∀ t, Normal K (M t) := hn
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
  letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
  letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
  letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
  exact build

end Q484.JointCrystal
