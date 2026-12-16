import Q484.Curve.TraceParameter
import Q484.Curve.IndexTrace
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

theorem index_scheme_rank_and_strict
    [DecidableEq DescentField] [DecidableEq (AlgebraicClosure ℚ)] [DecidableEq DescentCompletion] [DecidableEq ℚ_[2]]
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    (l : (Fin 5 → ℤ_[2]) →+ L) (il : Function.Injective l)
    (fl : traceIndexFinite (X := Fin 5 → ℤ_[2]) (Y := L) l)
    (c : (Fin 1 → ℤ_[2]) →+ C) (ic : Function.Injective c)
    (fc : traceIndexFinite (X := Fin 1 → ℤ_[2]) (Y := C) c)
    (A : AbelianVariety ℚ)
    (e : A.pointsOver ACField ≃+ geometricTrace GeoPoints)
    (he : ∀ (σ : ACField ≃ₐ[ℚ] ACField) (x : A.pointsOver ACField) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom ((e x).val j) = (e (σ • x)).val (absoluteFive σ j)) :
    finrank ℤ A.points = 2 ∧
    ∀ (p : ℕ) [Fact p.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
      [NormedAlgebra ℚ_[p] k] (emb : ACField →+* k)
      (logA : A.pointsOver ACField →+ (Fin 4 → k))
      (T : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k)),
      (∀ x j, Q484.Geometry.ParameterLimit (K := k) p (emb ∘ ellipticParameter)
        ((e x).val (Fin.succ j)) (T (logA x) j)) →
      divisionSet (A.extend ACField).range ⊂ logPreimage (A.extend ACField).range logA k := by
  obtain ⟨_,hr⟩ := index_trace_rank l il fl c ic fc
  obtain ⟨_,hΓ,ho⟩ := quintic_trace_obstruction globalPointTrace globalPointTrace_degree
    (globalPointTrace_sum algebraicFive) hr
  refine ⟨(schemeTrace_rank A e he).trans hΓ,?_⟩
  intro p _ k _ _ _ emb logA T hn
  obtain ⟨logE,hnE,ht⟩ := log_of_trace_coordinates p emb e logA T hn
  have hmap : (A.extend ACField).range.map e.toAddMonoidHom = quinticTraceGroup := by
    rw [← schemeTrace_range A e he]
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,⟨y,rfl⟩,rfl⟩
  exact scheme_strict e _ _ hmap logA (traceLog logE) T ht
    (ho logE (emb algebraicI) (elliptic_log_cm p emb algebraicI algebraicI_sq logE hnE))

end
end Q484.Curve

