import Q484.Signed.SigmaOriginOrder

namespace Q484.Signed
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
variable {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}

theorem sigma_XClass_diff (a : K) :
    algebraMap W.CoordinateRing W.FunctionField (XClass W a) =
    algebraMap W.CoordinateRing W.FunctionField (AdjoinRoot.of W.polynomial Polynomial.X) -
      algebraMap K W.FunctionField a := by
  rw [IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField,
    IsScalarTower.algebraMap_apply K (Polynomial K) W.CoordinateRing]
  unfold XClass
  rw [map_sub, map_sub, map_sub]
  rfl

theorem sigma_origin_function_factors [DecidableEq K] (kernel : AddSubgroup W.Point)
    (F : W.FunctionField →ₐ[K] LaurentSeries K)
    (hx : (F (algebraMap W.CoordinateRing W.FunctionField
      (AdjoinRoot.of W.polynomial Polynomial.X))).order = -2)
    (l : K) (hl : l ≠ 0) :
    ∃ (scalar : W.FunctionFieldˣ) (factor : kernel → W.FunctionFieldˣ),
      IsUnit (algebraMap K W.CoordinateRing l) ∧
      (scalar : W.FunctionField) = algebraMap W.CoordinateRing W.FunctionField
        (algebraMap K W.CoordinateRing l) ∧
      sigmaOriginOrder F scalar = 1 ∧
      (∀ T : kernel, T ≠ 0 → (factor T : W.FunctionField) =
        algebraMap W.CoordinateRing W.FunctionField (XClass W (sigmaPointX (T : W.Point)))) ∧
      (∀ T : kernel, T ≠ 0 → (sigmaOriginOrder F (factor T)).toAdd = -2) := by
  have hu := (isUnit_iff_ne_zero.mpr hl).map (algebraMap K W.CoordinateRing)
  let scalar := (hu.map (algebraMap W.CoordinateRing W.FunctionField)).unit
  have hxunit (a : K) : IsUnit (algebraMap W.CoordinateRing W.FunctionField (XClass W a)) := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply XClass_ne_zero a
    exact IsFractionRing.injective W.CoordinateRing W.FunctionField (h.trans (map_zero _).symm)
  let factor := fun T : kernel => (hxunit (sigmaPointX (T : W.Point))).unit
  refine ⟨scalar, factor, hu, rfl, ?_, fun T _ => rfl, fun T _ => ?_⟩
  · apply sigmaOriginOrder_scalar F scalar l
    rw [IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField]
    rfl
  · exact sigmaOriginOrder_pole F _ hx (factor T) _ (sigma_XClass_diff (W := W)
      (sigmaPointX (T : W.Point)))

end Q484.Signed

