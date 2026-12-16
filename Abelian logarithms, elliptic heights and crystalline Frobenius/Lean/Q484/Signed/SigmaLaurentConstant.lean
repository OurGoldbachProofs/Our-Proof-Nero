import Q484.Signed.SigmaOriginPullDX

namespace Q484.Signed
open PowerSeries Q484.Crystal

theorem sigma_laurent_constant {K : Type*} [Field K] [CharZero K]
    (x : LaurentSeries K) (h : sigmaLaurentD K x = 0) :
    ∃ c : K, x = algebraMap K (LaurentSeries K) c := by
  refine ⟨x.coeff 0, ?_⟩
  ext j
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  by_cases hj : j = 0
  · rw [hj, HahnSeries.coeff_single_same]
  · rw [HahnSeries.coeff_single_of_ne (by omega)]
    have e := sigmaLaurentD_coeff x j
    rw [h, HahnSeries.coeff_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (Int.cast_ne_zero.mpr hj)

set_option maxHeartbeats 1400000 in
theorem sigma_function_constant {K : Type*} [NormedField K] [CharZero K] [IsAlgClosed K]
    [IsUltrametricDist K] {E : WeierstrassCurve K} [E.IsElliptic]
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) {v : PowerSeries K} (d : SigmaFormalChart E v)
    (δ : Derivation K E.toAffine.FunctionField E.toAffine.FunctionField)
    (dx : δ (traceGenericX E.toAffine) = 2 * traceGenericY E.toAffine)
    (dy : δ (traceGenericY E.toAffine) = 3 * traceGenericX E.toAffine ^ 2 +
      2 * algebraMap K E.toAffine.FunctionField E.a₂ * traceGenericX E.toAffine +
      algebraMap K E.toAffine.FunctionField E.a₄)
    (x : E.toAffine.FunctionField) (hx : δ x = 0) :
    ∃ c : K, x = algebraMap K E.toAffine.FunctionField c := by
  let F := sigmaCanonical h1 h3 d 0
  let a := traceGenericX E.toAffine
  let b := traceGenericY E.toAffine
  change δ a = 2*b at dx
  change δ b = 3*a^2 + 2*algebraMap K E.toAffine.FunctionField E.a₂*a +
    algebraMap K E.toAffine.FunctionField E.a₄ at dy
  obtain ⟨ox,oy,_,hu,ht,_⟩ := sigmaCanonical_spec h1 h3 d
  have hs := sigma_origin_derivatives (sigmaLaurentD K) sigmaLaurentD_series E d (F a) (F b) ox oy hu ht
  have ex : sigmaLaurentD K (F a) = F (δ a) := by rw [hs.1,dx,map_mul,map_ofNat]
  have ey : sigmaLaurentD K (F b) = F (δ b) := by
    simp only [hs.2,dy,map_add,map_mul,map_pow,map_ofNat,F.commutes]
  have h : sigmaLaurentD K (F x) = 0 := by
    rw [sigma_derivation_extend F δ (sigmaLaurentD K) a b
      (sigma_function_field_gen E.toAffine) ex ey, hx, map_zero]
  obtain ⟨c,hc⟩ := sigma_laurent_constant (F x) h
  exact ⟨c, F.injective (hc.trans (F.commutes c).symm)⟩

end Q484.Signed
