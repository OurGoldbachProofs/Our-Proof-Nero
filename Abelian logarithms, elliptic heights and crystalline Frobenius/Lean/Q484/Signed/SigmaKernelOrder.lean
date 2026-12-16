import Q484.Signed.SigmaOriginFactors
namespace Q484.Signed
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing

variable {K : Type*} [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K}
    [IsDedekindDomain W.CoordinateRing] {B : Type*} [AddCommGroup B]

theorem sigma_kernel_order (f : W.Point →+ B) [Fintype f.ker]
    [DecidablePred (· ∈ f.ker)] (F : W.FunctionField →ₐ[K] LaurentSeries K)
    (hx : (F (algebraMap W.CoordinateRing W.FunctionField
      (AdjoinRoot.of W.polynomial Polynomial.X))).order = -2)
    (l : K) (hl : l ≠ 0) :
    ∃ (scalar : W.FunctionFieldˣ) (factor : f.ker → W.FunctionFieldˣ),
      IsUnit (algebraMap K W.CoordinateRing l) ∧
      (scalar : W.FunctionField) = algebraMap W.CoordinateRing W.FunctionField
        (algebraMap K W.CoordinateRing l) ∧
      sigmaOriginOrder F scalar = 1 ∧
      (∀ T : f.ker, T ≠ 0 → (factor T : W.FunctionField) =
        algebraMap W.CoordinateRing W.FunctionField (XClass W (sigmaPointX (T : W.Point)))) ∧
      (∀ T : f.ker, T ≠ 0 → (sigmaOriginOrder F (factor T)).toAdd = -2) ∧
      ∀ P : W.Point, P ≠ 0 →
        (sigmaFunctionOrder (sigmaOriginOrder F) P
          (scalar ^ 2 * ∏ T ∈ (Finset.univ : Finset f.ker).erase 0, factor T)).toAdd =
        2 * (if P ∈ f.ker then 1 else 0) := by
  classical
  obtain ⟨s,r,hu,hs,hs₀,hr,hr₀⟩ := sigma_origin_function_factors f.ker F hx l hl
  refine ⟨s,r,hu,hs,hs₀,hr,hr₀,fun P hP => ?_⟩
  have hf := sigma_isogeny_hfactor f.ker (sigmaFunctionOrder (sigmaOriginOrder F)) r
    (fun Q => sigmaIdealCount (sigmaPointIdeal Q))
    (fun Q _ I J hi hj => sigmaIdealCount_mul _ I J hi hj)
    (by
      intro Q _ T hT
      rw [sigmaIdealCount_prime _ _ (sigma_point_ideal_ne T) (sigma_point_ideal_prime hT)]
      by_cases h : Q = T
      · subst T
        simp
      · simp [h, (sigma_point_ideal_injective.ne h)])
    (by
      intro Q hQ T hT
      have ht : (T : W.Point) ≠ 0 := fun h => hT (Subtype.ext h)
      rw [sigmaFunctionOrder, dite_eq_right hQ, sigmaRationalOrder_algebraMap _ _ _ _ (hr T hT),
        ← sigmaXIdeal_span (T : W.Point) ht]
      exact sigmaPrimeAt_x Q T hQ ht)
    (by simpa [sigmaFunctionOrder] using hr₀)
  have hn : sigmaFunctionOrder (sigmaOriginOrder F) P s = 1 := by
    rw [sigmaFunctionOrder, dite_eq_right hP]
    exact congrArg Multiplicative.ofAdd
      (sigmaRationalOrder_unit _ (sigmaPrimeAt P hP) s _ hs hu)
  simpa [hP] using sigma_product_order f.ker P _ s r hn (hf P)
end Q484.Signed

