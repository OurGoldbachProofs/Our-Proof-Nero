import Mathlib

namespace Q484.Mixed
noncomputable section
open PowerSeries

variable {K : Type*} [Field K] (a : Kˣ)

def scaleSeries : PowerSeries K →ₐ[K] PowerSeries K where
  toRingHom := rescale (a : K)
  commutes' k := by
    change rescale (a : K) (C k) = C k
    ext n
    by_cases h : n = 0
    · subst n
      simp
    · simp [coeff_C, h]

@[simp] theorem scaleSeries_X :
    scaleSeries a X = C (a : K) * X := rescale_X _

@[simp] theorem scaleSeries_constantCoeff (f : PowerSeries K) :
    constantCoeff (scaleSeries a f) = constantCoeff f := by
  change constantCoeff (rescale (a : K) f) = constantCoeff f
  simpa only [coeff_zero_eq_constantCoeff, pow_zero, one_mul] using coeff_rescale f (a : K) 0

theorem scaleSeries_injective : Function.Injective (scaleSeries a) := by
  intro f g h
  change rescale (a : K) f = rescale (a : K) g at h
  have hi := congrArg (rescale (↑(a⁻¹) : K)) h
  simpa only [rescale_rescale, Units.mul_inv, rescale_one, RingHom.id_apply] using hi

private theorem scaleIntoFraction_injective :
    Function.Injective ((IsScalarTower.toAlgHom K (PowerSeries K)
      (FractionRing (PowerSeries K))).comp (scaleSeries a)) :=
  (IsFractionRing.injective (PowerSeries K)
      (FractionRing (PowerSeries K))).comp (scaleSeries_injective a)

def scaleFraction :
    FractionRing (PowerSeries K) →ₐ[K] FractionRing (PowerSeries K) :=
  IsFractionRing.liftAlgHom
    (g := (IsScalarTower.toAlgHom K (PowerSeries K)
      (FractionRing (PowerSeries K))).comp (scaleSeries a))
    (scaleIntoFraction_injective a)

@[simp] theorem scaleFraction_algebraMap (f : PowerSeries K) :
    scaleFraction a (algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) f) =
      algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) (scaleSeries a f) := by
  exact IsFractionRing.lift_algebraMap (K := FractionRing (PowerSeries K))
    (g := ((IsScalarTower.toAlgHom K (PowerSeries K)
      (FractionRing (PowerSeries K))).comp (scaleSeries a)).toRingHom)
    (scaleIntoFraction_injective a) f

end
end Q484.Mixed
