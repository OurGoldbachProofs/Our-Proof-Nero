import Q484.Crystal.TraceCurveValuations
import Q484.Mixed.ScaleSeries

namespace Q484.Signed
open PowerSeries WeierstrassCurve.Affine Q484.Crystal

variable {K : Type*} [Field K]

private theorem sigma_scale_injective (l : Kˣ) :
    Function.Injective ((algebraMap (PowerSeries K) (LaurentSeries K)).comp (rescale (l : K))) :=
  (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)).comp
    (Q484.Mixed.scaleSeries_injective l)

noncomputable def sigmaLaurentScale (l : Kˣ) : LaurentSeries K →+* LaurentSeries K :=
  IsFractionRing.lift (g := (algebraMap (PowerSeries K) (LaurentSeries K)).comp
    (rescale (l : K))) (sigma_scale_injective l)

theorem sigmaLaurentScale_series (l : Kˣ) (a : PowerSeries K) :
    sigmaLaurentScale l (algebraMap (PowerSeries K) (LaurentSeries K) a) =
      algebraMap (PowerSeries K) (LaurentSeries K) (rescale (l : K) a) :=
  IsFractionRing.lift_algebraMap (K := LaurentSeries K)
    (g := (algebraMap (PowerSeries K) (LaurentSeries K)).comp (rescale (l : K)))
    (sigma_scale_injective l) a

theorem sigma_scale_origin (l : Kˣ) (u : LaurentSeries K) (v : PowerSeries K)
    (h : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * u =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * v)) :
    algebraMap (PowerSeries K) (LaurentSeries K) (X^2 * C (l : K)^2) * sigmaLaurentScale l u =
      algebraMap (PowerSeries K) (LaurentSeries K)
        (1 + X^2 * (C (l : K)^2 * rescale (l : K) v)) := by
  have he := congrArg (sigmaLaurentScale l) h
  rw [map_mul, sigmaLaurentScale_series, sigmaLaurentScale_series,
    map_add (rescale (l : K)), map_one (rescale (l : K)), map_mul (rescale (l : K)),
    map_pow (rescale (l : K)), rescale_X] at he
  rw [show X^2 * C (l : K)^2 = (C (l : K) * X)^2 by ring, he]
  congr 1
  ring

theorem sigma_scale_subst_origin (l : Kˣ) (u : LaurentSeries K) (v : PowerSeries K)
    (h : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * u =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * v)) :
    algebraMap (PowerSeries K) (LaurentSeries K) (X^2 * C (l : K)^2) * sigmaLaurentScale l u =
      algebraMap (PowerSeries K) (LaurentSeries K)
        (1 + (C (l : K) * X)^2 * subst (C (l : K) * X) v) := by
  rw [sigma_scale_origin l u v h, rescale_eq_subst, PowerSeries.smul_eq_C_mul]
  congr 1
  ring

set_option maxHeartbeats 900000 in
theorem sigma_scale_kernel {A U : Type*} [AddGroup A] [Field U] [Algebra K U]
    {E : WeierstrassCurve K} [E.IsElliptic] [DecidableEq K]
    (f : A →+ E.toAffine.Point) [DecidablePred (· ∈ f.ker)]
    (F : E.toAffine.Point → U →ₐ[K] LaurentSeries K) (u : U) (v : PowerSeries K)
    (h0 : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F 0 u =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * v))
    (hfin : ∀ x y : K, ∀ h : E.toAffine.Nonsingular x y,
      traceExpansion (F (Point.some x y h) u) x)
    (l : Kˣ) (P : A) :
    ∃ vf : PowerSeries K,
      algebraMap (PowerSeries K) (LaurentSeries K) (X^2 * C (l : K)^2) *
        sigmaLaurentScale l (F (f P) u) =
      algebraMap (PowerSeries K) (LaurentSeries K)
        (C (if P ∈ f.ker then 1 else 0) + X^2 * vf) := by
  by_cases h : P ∈ f.ker
  · refine ⟨C (l : K)^2 * rescale (l : K) v, ?_⟩
    rw [if_pos h, map_one, show f P = 0 from h]
    exact sigma_scale_origin l _ _ h0
  simp only [ite_eq_right h, map_zero, zero_add]
  have nz : f P ≠ 0 := h
  cases e : f P with
  | zero => exact (nz e).elim
  | some x y hp =>
    obtain ⟨a,ha,_⟩ := hfin x y hp
    refine ⟨C (l : K)^2 * rescale (l : K) a, ?_⟩
    rw [← ha, sigmaLaurentScale_series, ← map_mul, mul_assoc]

end Q484.Signed
