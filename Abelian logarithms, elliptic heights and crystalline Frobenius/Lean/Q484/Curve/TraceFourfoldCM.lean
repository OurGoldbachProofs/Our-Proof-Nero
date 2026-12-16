import Q484.Curve.PoincareProjector
import Q484.Curve.TraceFourfold
import Q484.Curve.TraceEndAction
import Q484.Curve.IntegralCM
import Q484.Curve.RationalCM
import Q484.Curve.PointCM
import Q484.Curve.PointFaithful
namespace Q484.Curve
open Module Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section

private abbrev ACField := AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve (AlgebraicClosure ℚ))
local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve DescentCompletion)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

set_option maxHeartbeats 1800000 in
theorem trace_fourfold_cm
    [DecidableEq DescentField] [DecidableEq (AlgebraicClosure ℚ)] [DecidableEq DescentCompletion] [DecidableEq ℚ_[2]]
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    (l : (Fin 5 → ℤ_[2]) →+ L) (il : Function.Injective l)
    (fl : traceIndexFinite (X := Fin 5 → ℤ_[2]) (Y := L) l)
    (c : (Fin 1 → ℤ_[2]) →+ C) (ic : Function.Injective c)
    (fc : traceIndexFinite (X := Fin 1 → ℤ_[2]) (Y := C) c)
    (A : AbelianVariety ℚ)
    (e : A.pointsOver ACField ≃+ geometricTrace GeoPoints)
    (he : ∀ (σ : ACField ≃ₐ[ℚ] ACField) (x : A.pointsOver ACField) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom ((e x).val j) = (e (σ • x)).val (absoluteFive σ j))
    (chart : A.parameters (Fin 4)) (good : A.goodParameters chart)
    (cm : ∀ (f : endRing A ACField) (i j : Fin 5), ∃ a b : ℤ, ∀ x : GeoPoints,
      (e (f.val (e.symm (tracePair j 0 x)))).val i =
        a • x + b • ellipticCM algebraicI algebraicI_sq x)
    (reducibility :
      letI := baseTopology A ACField
      ∀ H : AddSubgroup (A.pointsOver ACField),
        IsClosed (H : Set (A.pointsOver ACField)) →
        IsConnected (H : Set (A.pointsOver ACField)) →
        (∀ σ : ACField ≃ₐ[ℚ] ACField, ∀ y ∈ H, σ • y ∈ H) →
        H ≠ ⊥ → H ≠ ⊤ →
        ∃ (n : ℕ) (f : endRing A ACField), 0 < n ∧ f * f = n • f ∧ f ≠ 0 ∧ f ≠ n • (1 : endRing A ACField)) :
    Function.Bijective (algebraMap ℚ (rationalEnds A ACField)) ∧
    simpleOnGeometricSubgroups A ACField ∧
    finrank ℚ (lieSpace A.variety A.origin) = 4 ∧
    finrank ℤ A.points = 2 ∧
    ∀ (p : ℕ) [Fact p.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
      [NormedAlgebra ℚ_[p] k] (emb : ACField →+* k)
      (logA : A.pointsOver ACField →+ (Fin 4 → k))
      (T : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k)),
      (∀ x j, Q484.Geometry.ParameterLimit (K := k) p (emb ∘ ellipticParameter)
        ((e x).val (Fin.succ j)) (T (logA x) j)) →
      divisionSet (A.extend ACField).range ⊂ logPreimage (A.extend ACField).range logA k := by
  obtain ⟨_,hker⟩ := index_trace_rank l il fl c ic fc
  have hr : finrank ℤ quinticTraceGroup = 2 :=
    kernelEmbedding_rank globalPointTrace algebraicFiveMap (globalPointTrace_sum algebraicFive) hker
  obtain ⟨u,hu,one,gal⟩ := integralCM (ellipticCM algebraicI algebraicI_sq)
    (ellipticCM_square algebraicI algebraicI_sq) (pointFaithful hr)
    (traceEndAction A e) (traceEndAction_injective A e) (traceEndAction_one A e) cm
    (fun σ => descentPointMap σ.toRingEquiv.toRingHom)
    pointCM_sur pointCM_pos pointCM_neg (traceEndAction_galois A e he)
  obtain ⟨r,faithful,unit,action⟩ := rationalCM A u hu one gal
  exact trace_fourfold l il fl c ic fc A e he chart good r faithful unit action (poincare_reducibility A (V := Module.End ℚ sumZeroFive × Module.End ℚ sumZeroFive) u hu reducibility)

end
end Q484.Curve


