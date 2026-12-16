import Q484.Signed.SigmaLaurentUnique
import Q484.Signed.SigmaScaleOrder
import Q484.Signed.SigmaShortEquation

namespace Q484.Signed
open Q484.Crystal WeierstrassCurve.Affine Filter PowerSeries

set_option maxHeartbeats 1600000 in
theorem sigma_parameter_pull
    {K : Type*} [NormedField K] [CharZero K] [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic] [Infinite E.toAffine.Point]
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Finite f.ker]
    [DecidableEq E.toAffine.FunctionField] (l : Kˣ) (source target : PowerSeries K)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (hsource : SigmaFormalChart E source) (htarget : SigmaFormalChart E' target)
    (A : TraceAtlas E.toAffine) (x y : E.toAffine.FunctionField)
    (ev : ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords E'.toAffine (f P) false ∧
      (A.F P y).coeff 0 = affineCoords E'.toAffine (f P) true)
    (oy : (sigmaCanonical h1 h3 hsource 0 y).order < 0)
    (et : -(sigmaCanonical h1 h3 hsource 0 x) / sigmaCanonical h1 h3 hsource 0 y =
      sigmaLaurentScale l (algebraMap (PowerSeries K) (LaurentSeries K) htarget.t)) :
    sigmaCanonical h1 h3 hsource 0 x =
      sigmaLaurentScale l (sigmaCanonical h1' h3' htarget 0 (traceGenericX E'.toAffine)) ∧
    sigmaCanonical h1 h3 hsource 0 y =
      sigmaLaurentScale l (sigmaCanonical h1' h3' htarget 0 (traceGenericY E'.toAffine)) := by
  obtain ⟨_,ov,eq,_,ht,_⟩ := sigmaCanonical_spec h1' h3' htarget
  have es := congrArg (sigmaLaurentScale l) ht
  rw [map_div₀, map_neg] at es
  refine sigma_laurent_unique E' _ _ _ _ oy ?_ ?_ ?_ ?_ (et.trans es.symm)
  · rw [sigma_scale_order, ov]
    norm_num
  · rw [es, sigma_scale_order]
    have ht1 : coeff 1 htarget.t = 1 := by
      have h := congrArg constantCoeff htarget.tangent
      rw [← coeff_zero_eq_constantCoeff, coeff_derivative] at h
      simpa [htarget.zero_t, htarget.zero_w] using h
    rw [sigma_laurent_order_of_coeff htarget.t 1 (by rw [ht1]; exact one_ne_zero)
      (by intro i hi; rw [show i = 0 by omega, coeff_zero_eq_constantCoeff, htarget.zero_t])]
    norm_num
  · simpa only [h1',h3',map_zero,zero_mul,add_zero] using
      sigma_short_rational A f x y (sigmaCanonical h1 h3 hsource 0) h1' h3' ev
  · simpa only [h1',h3',map_zero,zero_mul,add_zero] using
      sigma_short_scale E' (traceGenericX E'.toAffine) (traceGenericY E'.toAffine)
        (sigmaCanonical h1' h3' htarget 0) l h1' h3' eq

end Q484.Signed
