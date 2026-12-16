import Q484.Spread.MarkedModel
import Q484.Spread.UniversalDescent
import Q484.Geometry.GlobalCover

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [Algebra K L]
  {B : AbelianVariety K} {V : VectorExtension B}
  {ρ : Type} [Fintype ρ] {p : ℕ}

/-- The base field contains a square root of -1. Both universal properties
and the actual coordinate values of the marked logarithm are preserved. -/
theorem number_field_log (hv : V.universal)
    (C : V.parameters ρ) (hg : V.goodParameters C)
    (log : V.points →+ (ρ → L)) (hl : V.normalizedLog p C log)
    (x : V.points) (hd : B.cyclicDense (V.project (fieldSource K) x)) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F K)
      (_ : IsAlgClosure F K) (_ : Algebra F L) (_ : IsScalarTower F K L)
      (A : AbelianVariety F) (U : VectorExtension A)
      (c : U.parameters ρ) (l : U.points →+ (ρ → L)) (y : U.points),
      (∃ i : F, i^2 = -1) ∧ U.universal ∧ (baseChangeExtension K U).universal ∧
      U.goodParameters c ∧ (baseChangeExtension K U).goodParameters (changeChart K c) ∧
      U.normalizedLog p c l ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • U.project (fieldSource F) y).toMul) ∧ l y = log x := by
  obtain ⟨F, f, nf, alg, A, U, M, P, hp, c, y, hm, hp', hk, _, hi, hc, eq, hy, hdy⟩ :=
    exists_marked_model C hg x hd
  have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have ac : IsAlgClosure F K := ⟨inferInstance, inferInstance⟩
  let _ : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  let _ : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hu := model_universal (U := U) (V := V) M P hk hv
  refine ⟨F, f, nf, alg, ac, inferInstance, inferInstance, A, U, c,
    log.comp (P.extend hp), y, hi, universal_descent (K := K) hu, hu, hc, ?_, ?_,
    hdy, congrArg log hy⟩
  · exact ((baseChangeModel K U.total).vectorGoodParameters_iff
      (E := U) (D := baseChangeExtension K U)
      (origin_proj (U := U) (V := baseChangeExtension K U)
        (baseChangeModel K U.total) (baseChange_respectsAdd K U.total)) c).mpr hc
  · rw [← eq] at hl
    exact vectorNormalizedLog_pull (E := U) (D := V) c P.proj (origin_proj P hp)
      (P.extend hp) (P.extend_proj hp) hl

/-- Reduce the geometric assertion to excluding a nonzero rational
polynomial on a single marked number-field model. -/
theorem universalLogarithm_of_number_field
    (exclude : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
      (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
      [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
      Dense {z : L | IsAlgebraic ℚ_[p] z} →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra F K] [IsAlgClosure F K]
        [Algebra F L] [IsScalarTower F K L], (∃ i : F, i^2 = -1) →
      ∀ (A : AbelianVariety F) (U : VectorExtension A), U.universal →
      (baseChangeExtension K U).universal →
      ∀ (n : ℕ) (c : U.parameters (Fin n)), U.goodParameters c →
      (baseChangeExtension K U).goodParameters (changeChart K c) →
      ∀ l : U.points →+ (Fin n → L), U.normalizedLog p c l →
      ∀ y : U.points, DenseRange (fun m : ℤ => pointSupport A.variety
        (m • U.project (fieldSource F) y).toMul) →
      ∀ f : MvPolynomial (Fin n) ℚ, f ≠ 0 → MvPolynomial.aeval (l y) f = 0 → False) :
    allPlacesUniversalLogarithm := by
  intro K _ _ _ _ p _ L _ _ _ _ _ _ dense B V hv
  refine ⟨V.project_surjective (L := K) (𝟙 (Spec (.of K))), ?_⟩
  intro n C hg
  obtain ⟨log, hl, _⟩ := V.exists_unique_normalizedLog (L := L) p C hg
  refine ⟨log, hl, fun x hd => ?_⟩
  obtain ⟨F, ff, nf, alg, ac, af, tower, A, U, c, l, y, hi, hu, hu', hc, hc', hlog, hdy, hy⟩ :=
    number_field_log hv C hg log hl x hd
  rw [← hy]
  have h : AlgebraicIndependent ℚ (l y) := algebraicIndependent_iff.mpr
    (fun f hf => Classical.byContradiction fun hne =>
      exclude K p L dense F hi A U hu hu' n c hc hc' l hlog y hdy f hne hf)
  exact h.extendScalars K

end Q484.Spread
