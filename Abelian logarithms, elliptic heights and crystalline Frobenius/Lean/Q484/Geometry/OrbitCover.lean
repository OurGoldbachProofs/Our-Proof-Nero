import Q484.Geometry.OrbitMultiple
import Q484.Geometry.AmbientGroup
import Q484.Geometry.KernelContinuity
import Q484.Geometry.TorsorOpen

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
noncomputable section

variable {K : Type} [Field K] (L : Type) [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A)

attribute [local instance] ambientTopology AbelianVariety.ambientTopology

theorem cover_of_compact_orbits (p : ℕ) (hp : 0 < p) (hc : ‖(p : L)‖ < 1)
    (U : A.variety.left.Opens) (he : pointSupport A.variety (0 : A.points).toMul ∈ U)
    (σ : openSource A.variety U ⟶ E.total) (hσ : σ ≫ E.projection = openArrow A.variety U)
    (hb : ∀ y : A.points, ∃ B : Set (A.pointsOver L),
      IsCompact B ∧ ∀ n : ℕ, n • A.extend L y ∈ B)
    (H : AddSubgroup (E.ambientPoints L)) (hH : IsOpen (H : Set (E.ambientPoints L)))
    (x : E.points) : ∃ n : ℕ, 0 < n ∧
      n • restrictPoints E.total (fieldPointArrow K L) x ∈ H := by
  let _ := E.ambientTopologicalAddGroup L
  let _ := A.ambientTopologicalAddGroup L
  have ho := E.isOpenMap_project_of_section (L := L) U he σ hσ
  obtain ⟨B,hB,hx⟩ := hb (E.project (fieldSource K) x)
  refine projected_orbit_positive_multiple p hp hc (E.ambientKernel L)
    (E.ambientKernel_continuous L) (E.project (Over.mk (fieldSpecMap K L)))
    (E.project_ker_le_ambientKernel L) ho H hH _ B hB ?_
  intro n
  change n • Additive.ofMul ((fieldPointArrow K L ≫ x.toMul) ≫ E.projection) ∈ B
  rw [Category.assoc]
  exact hx n

end
end Q484.Geometry.VectorExtension
