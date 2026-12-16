import Q484.Geometry.ModelGrids
import Q484.Spread.Abelian
import Q484.Geometry.OpenFromCharts

open CategoryTheory AlgebraicGeometry Filter Topology Q484.Main
open scoped CategoryTheory.MonObj
namespace Q484.Geometry
noncomputable section
attribute [local instance] VectorExtension.ambientTopology

variable {K L : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A)
attribute [local instance] AbelianVariety.ambientTopology

theorem AbelianVariety.compact_orbit (A : AbelianVariety K)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (y : A.points) :
    ∃ C : Set (A.pointsOver L), IsCompact C ∧ ∀ n : ℕ, n • A.extend L y ∈ C := by
  obtain ⟨D,hD,hN,hDK,B,M,h⟩ := Q484.Spread.exists_abelian_model A
  have : Algebra.IsAlgebraic D K := Algebra.IsAlgebraic.tower_top (K := ℚ) D
  let _ : Algebra D L := ((algebraMap K L).comp (algebraMap D K)).toAlgebra
  let _ : IsScalarTower D K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨S,hs,hy⟩ := B.compact_number p L (M.pointAddEquiv h y)
  exact M.compact_marked_orbit h y S hs hy

theorem VectorExtension.cover_open_subgroup
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L]
    (H : AddSubgroup (E.ambientPoints L)) (hH : IsOpen (H : Set (E.ambientPoints L)))
    (x : E.points) : ∃ n : ℕ, 0 < n ∧
      n • restrictPoints E.total (fieldPointArrow K L) x ∈ H := by
  let _ := E.ambientTopologicalAddGroup L
  let _ := A.ambientTopologicalAddGroup L
  obtain ⟨_,_,hc,_⟩ := local_norm p L
  obtain ⟨B,hB,hx⟩ := A.compact_orbit (L := L) p (E.project (fieldSource K) x)
  refine projected_orbit_positive_multiple p (Fact.out : p.Prime).pos hc (E.ambientKernel L)
    (E.ambientKernel_continuous L) (E.project (Over.mk (fieldSpecMap K L)))
    (E.project_ker_le_ambientKernel L) (E.isOpenMap_project p L) H hH _ B hB ?_
  intro n
  change n • Additive.ofMul ((fieldPointArrow K L ≫ x.toMul) ≫ E.projection) ∈ B
  rw [Category.assoc]
  exact hx n

theorem VectorExtension.exists_unique_normalizedLog
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L]
    {n : ℕ} (C : E.parameters (Fin n)) (good : E.goodParameters C) :
    ∃! log : E.points →+ (Fin n → L), E.normalizedLog p C log := by
  have := E.ambientTopologicalAddGroup L
  obtain ⟨hu,ultra,hc,integral⟩ := local_norm p L
  obtain ⟨s,hs,hs0,hst,hts,ha,hi⟩ := Q484.Local.ambientInverse p E C ultra good
  obtain ⟨log,hl⟩ := E.normalizedLog_of_analytic_coordinates_cover C p
    (Fact.out : p.Prime).pos hc integral good
    (E.cover_open_subgroup p) s hs hs0 hst hts ha hi
  exact ⟨log,hl,fun f hf => E.normalizedLog_unique p C f log hf hl⟩

theorem AbelianVariety.exists_unique_normalizedLog (A : AbelianVariety K)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L]
    {n : ℕ} (C : A.parameters (Fin n)) (good : A.goodParameters C) :
    ∃! log : A.points →+ (Fin n → L), A.normalizedLog p C log :=
  A.trivialExtension.exists_unique_normalizedLog p C (A.trivial_goodParameters C good)

end
end Q484.Geometry


