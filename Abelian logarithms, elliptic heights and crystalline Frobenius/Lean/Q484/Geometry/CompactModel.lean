import Q484.Geometry.TowerContinuous
import Q484.Geometry.TowerMarking
import Q484.Geometry.AmbientOperations

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Spread.Model
open Q484.Geometry
noncomputable section
attribute [local instance] AbelianVariety.ambientTopology

variable {F K L : Type} [Field F] [Field K] [NontriviallyNormedField L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {A : AbelianVariety F} {B : AbelianVariety K} (M : Model A.variety B.variety)

theorem compact_marked_orbit (h : M.respectsAdd) (x : B.points)
    (D : AddSubgroup (A.pointsOver L)) (hc : IsCompact (D : Set (A.pointsOver L)))
    (hx : restrictPoints A.variety (fieldTowerArrow F K L) (M.pointAddEquiv h x) ∈ D) :
    ∃ C : Set (B.pointsOver L), IsCompact C ∧ ∀ n : ℕ, n • B.extend L x ∈ C := by
  let t : A.pointsOver L → B.pointsOver L := fun a => Additive.ofMul (M.towerUp a.toMul)
  have ht : Continuous t := M.towerUp_continuous (L := L)
  refine ⟨t '' (D : Set (A.pointsOver L)), hc.image ht, fun n => ?_⟩
  refine ⟨restrictPoints A.variety (fieldTowerArrow F K L) (n • M.pointAddEquiv h x), ?_, ?_⟩
  · rw [map_nsmul]
    exact D.nsmul_mem hx n
  · rw [← M.towerDown_marking (L := L) h x n]
    exact congrArg Additive.ofMul (M.towerUp_down _)

end
end Q484.Spread.Model
