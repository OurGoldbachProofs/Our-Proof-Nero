import Q484.Curve.GaussianOrder
import Q484.Curve.GeometricEllipticEnd
import Q484.Curve.PointCM

namespace Q484.Curve
open Module Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)
variable [DecidableEq Ω] (E : AbelianVariety ℚ)
  (t : E.pointsOver Ω ≃+ GeoPoints)
local notation "E₀" => ambientBase E.variety Ω
local notation "coordE" => (AddEquiv.trans (AddEquiv.symm (extendedPoints E)) t)
local notation "R" => (geometricEllipticEnd E t)

set_option maxHeartbeats 1300000 in
theorem ellipticCM_of_rank
    [Module.Finite ℤ ↥R] [FiniteDimensional ℚ (TensorProduct ℤ ℚ ↥R)]
    (hd : finrank ℚ (TensorProduct ℤ ℚ ↥R) ≤ 2)
    (sur : ∀ n : ℕ, 0 < n → Function.Surjective (fun x : GeoPoints => n • x))
    (hi : ellipticCM algebraicI algebraicI_sq ∈ R)
    (g : E₀ ⟶ E₀) (hg : IsMonHom g) :
    ∃ a b : ℤ, ∀ x : schemePoints E₀ (fieldSource Ω),
      coordE (Additive.ofMul (x.toMul ≫ g)) =
        a • coordE x + b • ellipticCM algebraicI algebraicI_sq (coordE x) := by
  let I : ↥R := ⟨ellipticCM algebraicI algebraicI_sq,hi⟩
  let r : ↥R := ⟨geometricEllipticAction E t g hg,geometricEllipticAction_mem E t g hg⟩
  have hI : I ^ 2 = -1 := by
    rw [pow_two]
    apply Subtype.ext
    apply AddMonoidHom.ext
    exact ellipticCM_square algebraicI algebraicI_sq
  have expansion : ∃ a b : ℤ, r = a • (1 : ↥R) + b • I := by
    by_cases h : (1 : ↥R) = 0
    · have hz (u : ↥R) : u = 0 := by rw [← mul_one u,h,mul_zero]
      exact ⟨0,0,(hz r).trans (hz _).symm⟩
    letI : Nontrivial ↥R := ⟨1,0,h⟩
    exact gaussianOrder (endTensorInjective R sur) I hI hd r
  obtain ⟨a,b,hg'⟩ := expansion
  refine ⟨a,b,fun x => ?_⟩
  rw [← geometricEllipticAction_apply E t g hg]
  have hval := congrArg (geometricEllipticEnd E t).subtype hg'
  rw [map_add,map_zsmul,map_zsmul,map_one] at hval
  exact DFunLike.congr_fun hval (coordE x)

end
end Q484.Curve



