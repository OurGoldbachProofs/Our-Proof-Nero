import Q484.Signed.CMSumDerivative
import Q484.Signed.SigmaKahlerPull
import Q484.Signed.SigmaShortEquation

namespace Q484.Signed
open Q484.Crystal PowerSeries WeierstrassCurve.Affine

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [IsAlgClosed K]
    {E : WeierstrassCurve K} [E.IsElliptic] {v : PowerSeries K}
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (d : SigmaFormalChart E v)

noncomputable def cmRayX (a : Kˣ) :=
  sigmaLaurentScale a (sigmaCanonical h1 h3 d 0 (traceGenericX E.toAffine))

noncomputable def cmRayY (a : Kˣ) :=
  sigmaLaurentScale a (sigmaCanonical h1 h3 d 0 (traceGenericY E.toAffine))

set_option maxHeartbeats 1800000 in
theorem cm_ray_derivative (a b : Kˣ) (r s : LaurentSeries K)
    (nx : cmRayX h1 h3 d a ≠ cmRayX h1 h3 d b)
    (ch : chordEquations (E.map (algebraMap K (LaurentSeries K)))
      (cmRayX h1 h3 d a) (cmRayY h1 h3 d a) (cmRayX h1 h3 d b) (cmRayY h1 h3 d b) r s) :
    sigmaLaurentD K r = algebraMap K (LaurentSeries K) ((a : K) + (b : K)) * (2*s) := by
  let F := sigmaCanonical h1 h3 d 0
  let x := traceGenericX E.toAffine
  let y := traceGenericY E.toAffine
  let ι := algebraMap K (LaurentSeries K)
  obtain ⟨ox,oy,eq,hx,ht,_⟩ := sigmaCanonical_spec h1 h3 d
  have der := sigma_origin_derivatives (sigmaLaurentD K) sigmaLaurentD_series E d
    (F x) (F y) ox oy hx ht
  have dx (u : Kˣ) : sigmaLaurentD K (sigmaLaurentScale u (F x)) =
      ι u * (2 * sigmaLaurentScale u (F y)) := by
    rw [sigma_scale_derivative,der.1,map_mul,map_ofNat]
  have dy (u : Kˣ) : sigmaLaurentD K (sigmaLaurentScale u (F y)) =
      ι u * (3 * sigmaLaurentScale u (F x)^2 + 2 * ι E.a₂ * sigmaLaurentScale u (F x) +
        ι E.a₄) := by
    rw [sigma_scale_derivative,der.2]
    simp only [map_add,map_mul,map_pow,map_ofNat,sigma_scale_constant,ι]
  have he (u : Kˣ) := sigma_short_scale E x y F u h1 h3 eq
  simp only [chordEquations,WeierstrassCurve.map,h1,h3,map_zero,zero_mul,add_zero] at ch
  rw [map_add]
  have da : sigmaLaurentD K (ι E.a₂) = 0 := Derivation.map_algebraMap _ _
  exact cm_sum_derivative_x (sigmaLaurentD K) (ι a) (ι b) (ι E.a₂) (ι E.a₄) (ι E.a₆)
    (cmRayX h1 h3 d a) (cmRayY h1 h3 d a) (cmRayX h1 h3 d b) (cmRayY h1 h3 d b) r s
    da nx (dx a) (dy a) (dx b) (dy b) (he a) (he b) ch.1 ch.2

end Q484.Signed

