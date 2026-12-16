import Q484.Curve.SubgroupCover
import Q484.Curve.LogAlgebraicSpan
import Q484.Curve.AlgebraicInverseActual
import Q484.Curve.SubgroupTangent

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Local
open scoped CategoryTheory.MonObj
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]

theorem log_span_actual {L : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra K L] (A : AbelianVariety K) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    {d : ℕ} (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (log : A.points →+ (Fin d → L)) (hn : A.normalizedLog p C log) :
    Submodule.span L (Set.range log) = ⊤ :=
  log_span_of_algebraic_inverse A.trivialExtension p C (A.trivial_goodParameters C good)
    log hn (algebraic_inverse A.trivialExtension C (A.trivial_goodParameters C good))

set_option maxHeartbeats 1700000 in
theorem subgroup_cover (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (H J S : AbelianVariety K) (u : H.variety ⟶ S.variety) (v : J.variety ⟶ S.variety)
    [IsMonHom u] [IsMonHom v]
    (cover : ∀ x : S.points, ∃ y z, mapPoints H S u y + mapPoints J S v z = x) :
    LinearMap.range (factorDifferential S H u) ⊔ LinearMap.range (factorDifferential S J v) = ⊤ := by
  exact subgroup_cover_of_span L p H J S u v
    (fun C good log hn => log_span_actual S p C good log hn) cover

end Q484.Curve

