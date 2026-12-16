import Q484.Geometry.CompactTower
import Q484.Geometry.FiniteDescent
import Q484.Geometry.NumberLocal

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety

attribute [local instance] ambientTopology

theorem compact_number {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] (A : AbelianVariety F)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L]
    [NormedAlgebra ℚ_[p] L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (x : A.pointsOver K) :
    ∃ B : AddSubgroup (A.pointsOver L), IsCompact (B : Set (A.pointsOver L)) ∧
      restrictPoints A.variety (fieldTowerArrow F K L) x ∈ B := by
  obtain ⟨E, he, y, hy⟩ := A.finite_descent L x
  let _ : NumberField E := NumberField.of_module_finite F E
  let M := ↥(numberLocal p E L)
  let _ : Algebra F M := ((algebraMap E M).comp (algebraMap F E)).toAlgebra
  let _ : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower F M L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply F E L, IsScalarTower.algebraMap_apply F E M]
    exact IsScalarTower.algebraMap_apply E M L _
  refine A.compact_tower_of_mem (numberLocal_continuous p E L) _
    ⟨restrictPoints A.variety (fieldTowerArrow F E M) y, ?_⟩
  refine Eq.trans ?_ hy
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change fieldSpecMap M L ≫ fieldSpecMap E M ≫ y.toMul.left =
    fieldSpecMap E L ≫ y.toMul.left
  rw [← Category.assoc]
  exact congrArg (fun f => f ≫ y.toMul.left) (Over.w (fieldTowerArrow E M L))

end Q484.Geometry.AbelianVariety
