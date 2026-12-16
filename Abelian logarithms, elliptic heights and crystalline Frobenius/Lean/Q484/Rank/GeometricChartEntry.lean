import Q484.Geometry.GeometricBasis
import Q484.Geometry.BasisScalar

open CategoryTheory AlgebraicGeometry Module Q484.Spread Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.Rank

def rationalBasisChart (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] (A : AbelianVariety ℚ) {n : ℕ}
    (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (D : (baseChangeAbelian K A).parameters (Fin n)) : Prop :=
  ∃ C : A.parameters (Fin n), A.goodParameters C ∧
    (∀ v i, Lie.eval A.variety A.origin v (C.germ i) = b.repr v i) ∧
    ∃ he : (baseChangeAbelian K A).origin.left ≫ (baseChangeModel K A.variety).proj =
      fieldSpecMap ℚ K ≫ A.origin.left,
      D = pullChart C (baseChangeModel K A.variety).proj he

/-- The same chart on the geometric variety works at every prime and for
every embedding into the complete target field. -/
theorem geometric_chart_entry (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] (A : AbelianVariety ℚ) {n : ℕ}
    (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin)) :
    ∃ D : (baseChangeAbelian K A).parameters (Fin n),
      (baseChangeAbelian K A).goodParameters D ∧ rationalBasisChart K A b D ∧
      ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
        [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [Algebra K L]
        (log : (baseChangeAbelian K A).points →+ (Fin n → L)),
        (baseChangeAbelian K A).normalizedLog p D log →
        ∀ (x : A.points) (i : Fin n),
          log ((baseChangeModel K A.variety).extend (baseChange_respectsAdd K A.variety) x) i =
          algebraMap ℚ_[p] L (A.basisLog b p ℚ_[p] x i) := by
  let B := baseChangeAbelian K A
  let M : Model A.variety B.variety := baseChangeModel K A.variety
  have h : M.respectsAdd := baseChange_respectsAdd K A.variety
  have he : B.origin.left ≫ M.proj = fieldSpecMap ℚ K ≫ A.origin.left := by
    have e := M.extend_proj h 0
    rw [map_zero] at e
    exact e
  obtain ⟨C,hc,ec⟩ := A.trivialExtension.basisChart b
  let D : B.parameters (Fin n) := pullChart C M.proj he
  refine ⟨D, (M.chartGood_iff he C).mpr hc, ⟨C,hc,ec,he,rfl⟩, ?_⟩
  intro p hp L hL hchar hnorm hcomp halg log hn x i
  have hres : A.normalizedLog p C (log.comp (M.extend h)) :=
    normalizedLog_pull C M.proj he (M.extend h) (M.extend_proj h) hn
  rw [A.basisLog_algebraMap b p L x i,
      A.normalizedLog_unique p C _ _ (A.basisLog_normalized b p L C hc ec) hres]
  rfl

end Q484.Rank
