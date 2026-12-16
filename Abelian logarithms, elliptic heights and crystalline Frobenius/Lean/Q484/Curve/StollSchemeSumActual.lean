import Q484.Curve.StollSchemeSumAll
import Q484.Curve.LogSpanActual

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

theorem stoll_scheme_all_subgroups (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra k L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (A : AbelianVariety k) {d : ℕ} (C : A.parameters (Fin d)) :
    ∃ (H : StollSubgroups A → AbelianVariety k)
      (inc : ∀ i, (H i).variety ⟶ A.variety) (mon : ∀ i, IsMonHom (inc i)),
      letI := mon
      (∀ i, IsClosedImmersion (inc i).left) ∧
      (∀ i, subgroupPoints (H i) A (inc i) = i.val) ∧
      (∃ i, subgroupLie (H i) A (inc i) C = ⊥) ∧
      (∀ i j, ∃ t, subgroupLie (H t) A (inc t) C =
        subgroupLie (H i) A (inc i) C ⊔ subgroupLie (H j) A (inc j) C ∧
        subgroupPoints (H i) A (inc i) ≤ subgroupPoints (H t) A (inc t) ∧
        subgroupPoints (H j) A (inc j) ≤ subgroupPoints (H t) A (inc t)) := by
  exact stoll_scheme_all_subgroups_of_span L p (fun S {_} D h log hn => log_span_actual S p D h log hn) A C

end Q484.Curve
