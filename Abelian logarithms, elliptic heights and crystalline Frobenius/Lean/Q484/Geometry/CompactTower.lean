import Q484.Geometry.ProperCompact
import Q484.Geometry.AmbientGroup
import Q484.Geometry.FieldTopology

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety

attribute [local instance] ambientTopology

variable {K M L : Type} [Field K] [NontriviallyNormedField M] [ProperSpace M]
  [NontriviallyNormedField L] [Algebra K M] [Algebra K L] [Algebra M L]
  [IsScalarTower K M L] (A : AbelianVariety K)

theorem compact_tower_range (h : Continuous (algebraMap M L)) :
    IsCompact ((restrictPoints A.variety (fieldTowerArrow K M L)).range :
      Set (A.pointsOver L)) := by
  let _ : CompactSpace (A.pointsOver M) := proper_fieldPoints_compact A.variety M
  have hc : Continuous (restrictPoints A.variety (fieldTowerArrow K M L) :
      A.pointsOver M → A.pointsOver L) := restrictPoints_fieldTower_continuous A.variety h
  exact isCompact_range hc

theorem compact_tower_of_mem (h : Continuous (algebraMap M L)) (y : A.pointsOver L)
    (hy : y ∈ (restrictPoints A.variety (fieldTowerArrow K M L)).range) :
    ∃ B : AddSubgroup (A.pointsOver L), IsCompact (B : Set (A.pointsOver L)) ∧ y ∈ B :=
  ⟨_, A.compact_tower_range h, hy⟩

theorem compact_tower_extend (h : Continuous (algebraMap M L)) (x : A.points) :
    ∃ B : AddSubgroup (A.pointsOver L), IsCompact (B : Set (A.pointsOver L)) ∧
      A.extend L x ∈ B := by
  refine A.compact_tower_of_mem h _ ⟨A.extend M x, ?_⟩
  apply Additive.toMul.injective
  change fieldTowerArrow K M L ≫ fieldPointArrow K M ≫ x.toMul =
    fieldPointArrow K L ≫ x.toMul
  rw [← Category.assoc, fieldTowerArrow_comp]

end Q484.Geometry.AbelianVariety
