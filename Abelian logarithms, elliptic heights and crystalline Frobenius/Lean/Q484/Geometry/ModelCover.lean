import Q484.Geometry.CompactModel
import Q484.Geometry.CompactNumber
import Q484.Geometry.OrbitCover
import Q484.Geometry.LocalNorm

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
noncomputable section
variable {F K L : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    {A : AbelianVariety K} {B : AbelianVariety F} (E : VectorExtension A)
attribute [local instance] ambientTopology AbelianVariety.ambientTopology

theorem cover_of_number_model (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (M : Q484.Spread.Model B.variety A.variety) (h : M.respectsAdd)
    (U : A.variety.left.Opens) (he : pointSupport A.variety (0 : A.points).toMul ∈ U)
    (σ : openSource A.variety U ⟶ E.total) (hσ : σ ≫ E.projection = openArrow A.variety U)
    (H : AddSubgroup (E.ambientPoints L)) (hH : IsOpen (H : Set (E.ambientPoints L)))
    (x : E.points) : ∃ n : ℕ, 0 < n ∧
      n • restrictPoints E.total (fieldPointArrow K L) x ∈ H := by
  obtain ⟨_,_,hc,_⟩ := local_norm p L
  refine E.cover_of_compact_orbits L p (Fact.out : p.Prime).pos hc U he σ hσ ?_ H hH x
  intro y
  obtain ⟨D,hD,hy⟩ := B.compact_number p L (M.pointAddEquiv h y)
  exact M.compact_marked_orbit h y D hD hy

end
end Q484.Geometry.VectorExtension
