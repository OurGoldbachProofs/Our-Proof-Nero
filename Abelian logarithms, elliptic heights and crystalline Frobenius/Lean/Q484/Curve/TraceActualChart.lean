import Q484.Curve.TraceLogActual
import Q484.Curve.TraceStrictLimits

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)

set_option maxHeartbeats 1700000 in
theorem trace_actual_chart [DecidableEq Ω] (E A : AbelianVariety ℚ)
    (t : E.pointsOver Ω ≃+ GeoPoints) (e : A.pointsOver Ω ≃+ geometricTrace GeoPoints)
    (π : Fin 4 → ((powerBaseObject A).variety ⟶ (powerBaseObject E).variety))
    [∀ i, IsMonHom (π i)]
    (hπ : IsLimit (Fan.mk (f := fun _ : Fin 4 => (powerBaseObject E).variety)
      (powerBaseObject A).variety π))
    (hcoords : ∀ i (x : (powerBaseObject A).points),
      t ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ π i))) =
        (e ((extendedPoints A).symm x)).val (Fin.succ i))
    (D : (powerBaseObject E).parameters (Fin 1)) (goodD : (powerBaseObject E).goodParameters D)
    (compat : ∀ (x : (powerBaseObject E).points)
      (hx : pointSupport (powerBaseObject E).variety x.toMul ∈ D.U),
      D.evalK x.toMul hx 0 = ellipticParameter (t ((extendedPoints E).symm x)))
    (q : ℕ) [Fact q.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
    [CompleteSpace k] [NormedAlgebra ℚ_[q] k] [Algebra Ω k]
    (strict : ∀ logE : GeoPoints →+ k,
      (∀ x, ParameterLimit (K := k) q ((algebraMap Ω k) ∘ ellipticParameter) x (logE x)) →
      divisionSet (A.extend Ω).range ⊂ logPreimage (A.extend Ω).range (traceLogWitness e logE) k) :
    ∃ logA : (powerBaseObject A).points →+ (Fin 4 → k),
      (powerBaseObject A).normalizedLog q (tracePullbackChart E A π D) logA ∧
      divisionSet (A.extend Ω).range ⊂
        logPreimage (A.extend Ω).range (logA.comp (extendedPoints A).toAddMonoidHom) k := by
  have hg := tracePullbackGood E A π D hπ goodD
  obtain ⟨logA,hn,_⟩ := (powerBaseObject A).exists_unique_normalizedLog (L := k) q
    (tracePullbackChart E A π D) hg
  refine ⟨logA,hn,?_⟩
  exact traceStrict_of_coordinate_limits q (algebraMap Ω k) e (A.extend Ω).range
    strict (logA.comp (extendedPoints A).toAddMonoidHom)
    (LinearEquiv.refl k _) (actualCoordinates E A t e π hπ hcoords D goodD compat q logA hn)

end
end Q484.Curve
