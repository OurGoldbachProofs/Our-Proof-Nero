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
    (p : ℕ) [Fact p.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
    [CompleteSpace k] [NormedAlgebra ℚ_[p] k] [Algebra Ω k]

include hπ coord good in
set_option maxHeartbeats 3000000 in
theorem traceProjectionLog (log : (powerBaseObject A).points →+ (Fin 4 → k))
    (hnorm : (powerBaseObject A).normalizedLog p (tracePullbackChart E A π C) log)
    (logE : (powerBaseObject E).points →+ (Fin 1 → k))
    (hnormE : (powerBaseObject E).normalizedLog p C logE) :
    ∀ (x : A.pointsOver Ω) (j : Fin 4),
      log (extendedPoints A x) j = logE (extendedPoints E (t.symm ((e x).val j.succ))) 0 := by
  intro x j
  let ev : geometricTrace GeoPoints →+ GeoPoints := {
    toFun := fun y => y.val j.succ
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  let P : (powerBaseObject A).points →+ (powerBaseObject E).points :=
    (extendedPoints E).toAddMonoidHom.comp (t.symm.toAddMonoidHom.comp
      (ev.comp (e.toAddMonoidHom.comp (extendedPoints A).symm.toAddMonoidHom)))
  have proj (y : (powerBaseObject A).points) :
      P y = Additive.ofMul (y.toMul ≫ π j) := by
    change extendedPoints E (t.symm ((e ((extendedPoints A).symm y)).val j.succ)) = _
    rw [← coord j y, t.symm_apply_apply, (extendedPoints E).apply_symm_apply]
    rfl
  have px : P (extendedPoints A x) = extendedPoints E (t.symm ((e x).val j.succ)) := by
    change extendedPoints E (t.symm ((e ((extendedPoints A).symm (extendedPoints A x))).val j.succ)) = _
    rw [(extendedPoints A).symm_apply_apply]
  rw [← px]
  let u := fun z : (powerBaseObject E).points => (powerBaseObject E).parameterValues (L := k) C z 0
  apply parameterLimit_unique (K := k) p u (P (extendedPoints A x))
  · have hdgood := tracePullbackGood E A π C hπ good
    obtain ⟨n,hn,h⟩ := hnorm (extendedPoints A x)
    obtain ⟨r,hr,hm⟩ := multiplesInChart (k := k) (powerBaseObject A).trivialExtension
      (tracePullbackChart E A π C)
      ((powerBaseObject A).trivial_goodParameters (tracePullbackChart E A π C) hdgood)
      (tracePullbackChart E A π C).U (tracePullbackChart E A π C).he p (extendedPoints A x)
    refine ⟨r*n, Nat.mul_pos hr hn, fun m hpos => ?_⟩
    have ht := (tendsto_pi_nhds.mp (h (m*r) (Nat.mul_pos hpos hr))) j
    rw [Nat.mul_assoc m r n] at ht
    change Tendsto _ _ (𝓝 ((m*(r*n)) • (log (extendedPoints A x) j)))
    refine ht.congr' (Eventually.of_forall fun a => ?_)
    let X : (powerBaseObject A).points := extendedPoints A x
    let y : (powerBaseObject A).points := (p^a) • ((m*(r*n)) • X)
    have hd : pointSupport (powerBaseObject A).variety y.toMul ∈ (tracePullbackChart E A π C).U := by
      unfold y
      rw [← mul_smul, show p^a * (m*(r*n)) = (p^a*m*n)*r by ring, mul_smul]
      exact hm (p^a*m*n)
    have hv : (powerBaseObject A).parameterValues (L := k) (tracePullbackChart E A π C) y j = u (P y) := by
      rw [proj y]
      unfold u AbelianVariety.parameterValues
      rw [dite_eq_left hd, tracePullbackEval E A π C y hd j]
      have he : pointSupport (powerBaseObject E).variety
          (Additive.ofMul (y.toMul ≫ π j)).toMul ∈ C.U := tracePullbackMem E A π C y hd j
      rw [dite_eq_left he]
      rfl
    have hy : P y = (p^a) • ((m*(r*n)) • P (extendedPoints A x)) := by
      unfold y
      rw [map_nsmul, map_nsmul]
    rw [hy] at hv
    exact congrArg (fun z : k => ((p : k)^a)⁻¹ • z) hv
  · obtain ⟨n,hn,h⟩ := hnormE (P (extendedPoints A x))
    exact ⟨n,hn,fun m hm => (tendsto_pi_nhds.mp (h m hm)) 0⟩

end
end Q484.Curve
