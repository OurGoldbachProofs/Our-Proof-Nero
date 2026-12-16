import Q484.Curve.TraceActualChart
import Q484.Curve.TraceFourfoldExistence
namespace Q484.Curve
open Module Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)


set_option maxHeartbeats 650000 in
theorem trace_actual_package [DecidableEq Ω] (E A : AbelianVariety ℚ)
    (t : E.pointsOver Ω ≃+ GeoPoints) (e : A.pointsOver Ω ≃+ geometricTrace GeoPoints)
    (D : (powerBaseObject E).parameters (Fin 1)) (goodD : (powerBaseObject E).goodParameters D)
    (compat : ∀ (x : (powerBaseObject E).points)
      (hx : pointSupport (powerBaseObject E).variety x.toMul ∈ D.U),
      D.evalK x.toMul hx 0 = ellipticParameter (t ((extendedPoints E).symm x)))
    (proj : ∃ π : Fin 4 → (ambientBase A.variety Ω ⟶ ambientBase E.variety Ω),
      (∀ i, IsMonHom (π i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 4 => ambientBase E.variety Ω)
        (ambientBase A.variety Ω) π)) ∧
      ∀ i (x : schemePoints (ambientBase A.variety Ω) (fieldSource Ω)),
        t ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ π i))) =
          (e ((extendedPoints A).symm x)).val (Fin.succ i))
    (strict : ∀ (q : ℕ) [Fact q.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
        [NormedAlgebra ℚ_[q] k] (emb : Ω →+* k) (logE : GeoPoints →+ k),
        (∀ x, ParameterLimit (K := k) q (emb ∘ ellipticParameter) x (logE x)) →
        divisionSet (A.extend Ω).range ⊂
          logPreimage (A.extend Ω).range (traceLogWitness e logE) k) :
      ∃ D4 : (powerBaseObject A).parameters (Fin 4),
        (powerBaseObject A).goodParameters D4 ∧
        ∀ (q : ℕ) [Fact q.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
          [CompleteSpace k] [NormedAlgebra ℚ_[q] k] [Algebra Ω k],
          ∃ logA : (powerBaseObject A).points →+ (Fin 4 → k),
            (powerBaseObject A).normalizedLog q D4 logA ∧
            divisionSet (A.extend Ω).range ⊂
              logPreimage (A.extend Ω).range (logA.comp (extendedPoints A).toAddMonoidHom) k := by
  obtain ⟨π,hmon,⟨hπ⟩,hcoords⟩ := proj
  let π' : Fin 4 → ((powerBaseObject A).variety ⟶ (powerBaseObject E).variety) := π
  letI : ∀ i, IsMonHom (π' i) := hmon
  refine ⟨tracePullbackChart E A π' D,tracePullbackGood E A π' D hπ goodD,?_⟩
  intro q _ k _ _ _ _ _
  exact trace_actual_chart E A t e π' hπ hcoords D goodD compat q (k := k)
    (strict q (algebraMap Ω k))

end
end Q484.Curve
