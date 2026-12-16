import Q484.Curve.PullbackTraceChart
import Q484.Curve.EllipticLogActual
import Q484.Curve.ExtendedEnd

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)
variable [DecidableEq Ω] (E A : AbelianVariety ℚ)
variable (t : E.pointsOver Ω ≃+ GeoPoints)
    (e : A.pointsOver Ω ≃+ geometricTrace GeoPoints)
    (π : Fin 4 → ((powerBaseObject A).variety ⟶ (powerBaseObject E).variety)) [∀ i, IsMonHom (π i)]
    (hπ : IsLimit (Fan.mk (f := fun _ : Fin 4 => (powerBaseObject E).variety) (powerBaseObject A).variety π))
    (coord : ∀ i (x : (powerBaseObject A).points),
      t ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ π i))) =
        (e ((extendedPoints A).symm x)).val (Fin.succ i))
    (C : (powerBaseObject E).parameters (Fin 1)) (good : (powerBaseObject E).goodParameters C)
    (compat : ∀ (x : (powerBaseObject E).points) (hx : pointSupport (powerBaseObject E).variety x.toMul ∈ C.U),
      C.evalK x.toMul hx 0 = ellipticParameter (t ((extendedPoints E).symm x)))
    (p : ℕ) [Fact p.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
    [CompleteSpace k] [NormedAlgebra ℚ_[p] k] [Algebra Ω k]

include hπ coord good compat in
set_option maxHeartbeats 3000000 in
theorem actualCoordinates (log : (powerBaseObject A).points →+ (Fin 4 → k))
    (hnorm : (powerBaseObject A).normalizedLog p (tracePullbackChart E A π C) log) :
    ∀ (x : A.pointsOver Ω) (j : Fin 4), ParameterLimit (K := k) p
      ((algebraMap Ω k) ∘ ellipticParameter) ((e x).val j.succ) (log (extendedPoints A x) j) := by
  have hdgood := tracePullbackGood E A π C hπ good
  have eval (y : (powerBaseObject A).points) (hy : pointSupport (powerBaseObject A).variety y.toMul ∈ (tracePullbackChart E A π C).U) (j : Fin 4) :
      (tracePullbackChart E A π C).evalK y.toMul hy j = ellipticParameter ((e ((extendedPoints A).symm y)).val j.succ) :=
    (tracePullbackEval E A π C y hy j).trans
      ((compat (Additive.ofMul (y.toMul ≫ π j)) (tracePullbackMem E A π C y hy j)).trans
        (congrArg ellipticParameter (coord j y)))
  intro x j
  obtain ⟨n,hn,h⟩ := hnorm (extendedPoints A x)
  obtain ⟨r,hr,hm⟩ := multiplesInChart (k := k) (powerBaseObject A).trivialExtension (tracePullbackChart E A π C)
    ((powerBaseObject A).trivial_goodParameters (tracePullbackChart E A π C) hdgood) (tracePullbackChart E A π C).U (tracePullbackChart E A π C).he p (extendedPoints A x)
  refine ⟨r*n, Nat.mul_pos hr hn, fun m hpos => ?_⟩
  have ht := (tendsto_pi_nhds.mp (h (m*r) (Nat.mul_pos hpos hr))) j
  rw [Nat.mul_assoc m r n] at ht
  change Tendsto _ _ (𝓝 ((m*(r*n)) • (log (extendedPoints A x) j)))
  refine ht.congr' (Eventually.of_forall fun a => ?_)
  let y : (powerBaseObject A).points := extendedPoints A x
  have hd : pointSupport (powerBaseObject A).variety
      ((p^a) • ((m*(r*n)) • y)).toMul ∈ (tracePullbackChart E A π C).U := by
    rw [← mul_smul, show p^a * (m*(r*n)) = (p^a*m*n)*r by ring, mul_smul]
    exact hm (p^a*m*n)
  have hv : (powerBaseObject A).parameterValues (L := k) (tracePullbackChart E A π C)
      ((p^a) • ((m*(r*n)) • y)) j =
      algebraMap Ω k (ellipticParameter (p^a • ((m*(r*n)) • (e x).val j.succ))) := by
    rw [AbelianVariety.parameterValues, dif_pos hd, eval _ hd j]
    have he : (extendedPoints A).symm ((p^a) • ((m*(r*n)) • y)) =
        (p^a) • ((m*(r*n)) • x) := by
      exact (map_nsmul (extendedPoints A).symm (p^a) ((m*(r*n)) • y)).trans
        (congrArg (fun z => (p^a) • z) ((map_nsmul (extendedPoints A).symm (m*(r*n)) y).trans
          (congrArg (fun z => (m*(r*n)) • z) ((extendedPoints A).symm_apply_apply x))))
    rw [he, map_nsmul, map_nsmul]
    rfl
  exact congrArg (fun z : k => ((p : k)^a)⁻¹ • z) hv

end
end Q484.Curve
