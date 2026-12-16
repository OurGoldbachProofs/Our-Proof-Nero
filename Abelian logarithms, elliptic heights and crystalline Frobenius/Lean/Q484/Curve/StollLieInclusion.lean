import Q484.Curve.StollSchemeSumActual
import Q484.Curve.SubgroupFaithful

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1600000

theorem subgroupPoints_of_lie {F : Type} [Field F] [IsAlgClosed F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra F L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (A : AbelianVariety F) {d : ℕ} (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (H J : AbelianVariety F) (i : H.variety ⟶ A.variety) (j : J.variety ⟶ A.variety)
    [IsMonHom i] [IsMonHom j] [IsClosedImmersion j.left]
    (lie : subgroupLie H A i C ≤ subgroupLie J A j C) :
    subgroupPoints H A i ≤ subgroupPoints J A j := by
  obtain ⟨S,s,ms,cs,eq⟩ := stoll_scheme_sum A J H j i
  obtain ⟨hl,hj,hi⟩ := stoll_scheme_sum_lie L p
    (fun T {_} D hc log hn => log_span_actual T p D hc log hn) A J H S C j i s eq
  apply hi.trans
  apply subgroup_points_reverse A C good J S j s hj
  rw [hl]
  exact sup_le le_rfl lie

end Q484.Curve
