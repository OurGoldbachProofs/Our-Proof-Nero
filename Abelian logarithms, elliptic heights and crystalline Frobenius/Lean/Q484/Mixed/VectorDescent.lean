import Q484.Division.Torsion
import Q484.Division.Lift

open Q484.Geometry Q484.Readout Q484.Division CategoryTheory
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

variable {K Ω L : Type} [Field K] [Field Ω] [Field L]
  [Algebra K Ω] [Algebra K L] [Algebra Ω L] [IsScalarTower K Ω L]
  [IsAlgClosed Ω] [CharZero Ω] [CharZero L]
  {A : AbelianVariety K} (E : VectorExtension A)

theorem vector_division_descends (h : A.MilneFiniteFlat) {N : ℕ} (hN : 0 < N)
    (Q : schemePoints E.total (Over.mk (fieldSpecMap K L)))
    (P : schemePoints E.total (Over.mk (fieldSpecMap K Ω)))
    (hq : N • Q = towerPoints K Ω L E.total P) :
    ∃ x, towerPoints K Ω L E.total x = Q := by
  have hp : N • E.project _ Q = towerPoints K Ω L A.variety (E.project _ P) := by
    rw [← map_nsmul, hq]
    exact project_restrict E (towerArrow K Ω L) P
  obtain ⟨y, hy⟩ := division_point_descends Ω A (h N hN).1 _ _ hp
  have hm : N • y = E.project _ P := by
    apply towerPoints_injective K Ω L A.variety
    rw [map_nsmul, hy, hp]
  obtain ⟨x, hx, _⟩ := lift_division_unique E (fieldSpecMap K Ω) hN P y hm
  refine ⟨x, project_division_injective E (fieldSpecMap K L) hN ?_ ?_⟩
  · rw [← map_nsmul, hx.1, hq]
  · exact (project_restrict E (towerArrow K Ω L) x).trans
      ((congrArg (towerPoints K Ω L A.variety) hx.2).trans hy)

theorem vector_torsion_descends (h : A.MilneFiniteFlat) (N : ℕ) (hN : 0 < N)
    (Q : schemePoints E.total (Over.mk (fieldSpecMap K L))) (hq : N • Q = 0) :
    ∃ x, towerPoints K Ω L E.total x = Q :=
  vector_division_descends E h hN Q 0 (hq.trans (map_zero _).symm)

end Q484.Mixed
