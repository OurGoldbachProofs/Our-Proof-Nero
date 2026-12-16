import Q484.Curve.GeometricEllipticEnd
import Q484.Curve.PointCM
import Q484.Rank.PowerBaseObject
import Q484.Geometry.LogAbelian

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)

theorem oneDimensionalScalarLog (A : AbelianVariety Ω)
    (g : A.variety ⟶ A.variety) [IsMonHom g]
    (C : A.parameters (Fin 1)) (good : A.goodParameters C)
    (p : ℕ) [Fact p.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
    [CompleteSpace k] [Algebra Ω k] [NormedAlgebra ℚ_[p] k]
    (logE : A.points →+ (Fin 1 → k)) (hn : A.normalizedLog p C logE) :
    ∃ a : k, ∀ x : A.points,
      logE (Additive.ofMul (x.toMul ≫ g)) 0 = a • logE x 0 := by
  have ht : ∃ T : (Fin 1 → k) →ₗ[k] (Fin 1 → k),
      ∀ x : A.points, logE (Additive.ofMul (x.toMul ≫ g)) = T (logE x) :=
    ⟨_,fun x => A.normalizedLog_natural A g C good C good p logE hn logE hn x⟩
  obtain ⟨T,hT⟩ := ht
  refine ⟨T 1 0, fun x => ?_⟩
  have hv : logE x = logE x 0 • (1 : Fin 1 → k) := by
    funext i
    rw [Subsingleton.elim i 0]
    simp
  rw [hT, hv, map_smul]
  simp [mul_comm]

set_option maxHeartbeats 1000000 in
theorem ellipticScalarLog [DecidableEq Ω] (E : AbelianVariety ℚ)
    (t : E.pointsOver Ω ≃+ GeoPoints)
    (hi : ellipticCM algebraicI algebraicI_sq ∈ geometricEllipticEnd E t)
    (C : (powerBaseObject E).parameters (Fin 1))
    (good : (powerBaseObject E).goodParameters C)
    (p : ℕ) [Fact p.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
    [CompleteSpace k] [Algebra Ω k] [NormedAlgebra ℚ_[p] k]
    (logE : (powerBaseObject E).points →+ (Fin 1 → k))
    (hn : (powerBaseObject E).normalizedLog p C logE) :
    ∃ a : k, ∀ x : GeoPoints,
      logE (extendedPoints E (t.symm (ellipticCM algebraicI algebraicI_sq x))) 0 =
        a • logE (extendedPoints E (t.symm x)) 0 := by
  obtain ⟨g,hg,h⟩ := (mem_geometricEllipticEnd E t _).mp hi
  let e : (powerBaseObject E).points ≃+ GeoPoints := (extendedPoints E).symm.trans t
  obtain ⟨a,ha⟩ := @oneDimensionalScalarLog (powerBaseObject E) g hg C good p _
    k _ _ _ _ _ logE hn
  refine ⟨a,fun x => ?_⟩
  have he : ellipticCM algebraicI algebraicI_sq (e (e.symm x)) =
      e (Additive.ofMul ((e.symm x).toMul ≫ g)) := h (e.symm x)
  rw [e.apply_symm_apply] at he
  change logE (e.symm (ellipticCM algebraicI algebraicI_sq x)) 0 = a • logE (e.symm x) 0
  rw [he, e.symm_apply_apply]
  exact ha (e.symm x)

end
end Q484.Curve
