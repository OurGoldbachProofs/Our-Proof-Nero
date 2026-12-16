import Q484.Height.BernardiChartMap
import Q484.Height.BernardiSumMap
import Q484.Signed.SigmaEllipticValues

namespace Q484.Signed
open PowerSeries WeierstrassCurve.Affine Q484.Height

theorem sigma_chart_base_change {p : ℕ} [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CharZero K] [DecidableEq K] [DecidableEq ℚ_[p]]
    {E : WeierstrassCurve ℚ_[p]} {v : PowerSeries ℚ_[p]} {v' : PowerSeries K}
    (d : SigmaFormalChart E v) (d' : SigmaFormalChart (E.map (algebraMap ℚ_[p] K)) v')
    {z : ℚ_[p]} {P : E.toAffine.Point} (h : d.atPoint z P) :
    d'.atPoint (algebraMap ℚ_[p] K z) (Point.baseChange (W' := E.toAffine) ℚ_[p] K P) := by
  let e := bernardiChartMap (algebraMap ℚ_[p] K) d
  have ew := sigma_chart_derivative_w (E.map (algebraMap ℚ_[p] K)) e.t e.w e.zero_t e.zero_w e.equation e.tangent
  have dw := sigma_chart_derivative_w (E.map (algebraMap ℚ_[p] K)) d'.t d'.w d'.zero_t d'.zero_w d'.equation d'.tangent
  obtain ⟨ht,hw⟩ := sigma_chart_ode_unique (E.map (algebraMap ℚ_[p] K)) d'.t d'.w e.t e.w d'.zero_t d'.zero_w
    d'.tangent dw e.zero_t e.zero_w e.tangent ew
  obtain ⟨a,b,ha,hb,nb,hp,rfl⟩ := h
  refine ⟨algebraMap ℚ_[p] K a,algebraMap ℚ_[p] K b,?_,?_,?_,?_⟩
  · rw [ht]
    exact bernardi_series_value_map K ha
  · rw [hw]
    exact bernardi_series_value_map K hb
  · exact fun he => nb ((algebraMap ℚ_[p] K).injective (he.trans (map_zero _).symm))
  · rw [← map_div₀, ← map_one (algebraMap ℚ_[p] K), ← map_neg, ← map_div₀]
    have witness (Q : (E.map (algebraMap ℚ_[p] K)).toAffine.Point) :
        match Q with
        | .zero => True
        | .some r s h => ∃ h' : (E.map (algebraMap ℚ_[p] K)).toAffine.Nonsingular r s,
            Point.some r s h = Point.some r s h' := by
      cases Q with
      | zero => trivial
      | some r s h => exact ⟨h,rfl⟩
    exact witness (Point.baseChange (W' := E.toAffine) ℚ_[p] K (Point.some _ _ hp))

theorem sigma_chart_base_change_coords {p : ℕ} [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CharZero K]
    {E : WeierstrassCurve ℚ_[p]} {E' : WeierstrassCurve K}
    {v : PowerSeries ℚ_[p]} {v' : PowerSeries K}
    (d : SigmaFormalChart E v) (d' : SigmaFormalChart E' v')
    (he : E.map (algebraMap ℚ_[p] K) = E')
    {z a b : ℚ_[p]} {hp : E.toAffine.Nonsingular a b}
    {a' b' : K} {hp' : E'.toAffine.Nonsingular a' b'}
    (h : d.atPoint z (Point.some a b hp)) (hx : algebraMap ℚ_[p] K a = a') (hy : algebraMap ℚ_[p] K b = b') :
    d'.atPoint (algebraMap ℚ_[p] K z) (Point.some _ _ hp') := by
  subst E' a' b'
  classical
  exact sigma_chart_base_change K d d' h

end Q484.Signed






