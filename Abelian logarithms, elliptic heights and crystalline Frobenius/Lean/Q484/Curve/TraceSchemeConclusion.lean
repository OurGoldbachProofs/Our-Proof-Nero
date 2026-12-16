import Q484.Curve.NormalizedCounterexample
import Q484.Curve.SchemeTrace
import Q484.Curve.SchemeStrict
import Q484.Curve.TraceSchemeSimple

namespace Q484.Curve
open Module Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

private abbrev ACField := AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve (AlgebraicClosure ℚ))
local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve DescentCompletion)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

theorem trace_scheme_rank_and_strict
    [DecidableEq DescentField] [DecidableEq (AlgebraicClosure ℚ)] [DecidableEq DescentCompletion] [DecidableEq ℚ_[2]]
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [CompactSpace L]
    [TopologicalSpace C] [IsTopologicalAddGroup C] [CompactSpace C]
    (U : AddSubgroup L) (hU : IsOpen (U : Set L)) (u : (Fin 5 → ℤ_[2]) ≃+ U)
    (V : AddSubgroup C) (hV : IsOpen (V : Set C)) (v : (Fin 1 → ℤ_[2]) ≃+ V)
    (A : AbelianVariety ℚ)
    (e : A.pointsOver ACField ≃+ geometricTrace GeoPoints)
    (he : ∀ (σ : ACField ≃ₐ[ℚ] ACField) (x : A.pointsOver ACField) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom ((e x).val j) = (e (σ • x)).val (absoluteFive σ j)) :
    finrank ℤ A.points = 2 ∧
    ∀ (p : ℕ) [Fact p.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
      [NormedAlgebra ℚ_[p] k] (emb : ACField →+* k)
      (logE : GeoPoints →+ k)
      (logA : A.pointsOver ACField →+ (Fin 4 → k))
      (T : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k)),
      (∀ x, Q484.Geometry.ParameterLimit (K := k) p (emb ∘ ellipticParameter) x (logE x)) →
      (∀ x, T (logA x) = traceLog logE (e x)) →
      divisionSet (A.extend ACField).range ⊂ logPreimage (A.extend ACField).range logA k := by
  obtain ⟨_,_,hr,hs⟩ := quintic_normalized_counterexample U hU u V hV v
  refine ⟨(schemeTrace_rank A e he).trans hr,?_⟩
  intro p _ k _ _ _ emb logE logA T hn ht
  have hmap : (A.extend ACField).range.map e.toAddMonoidHom = quinticTraceGroup := by
    rw [← schemeTrace_range A e he]
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,⟨y,rfl⟩,rfl⟩
  exact scheme_strict e _ _ hmap logA (traceLog logE) T ht (hs p emb logE hn)

end
end Q484.Curve

