import Mathlib

namespace Q484.Signed
open scoped nonZeroDivisors
open FractionalIdeal IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

noncomputable def sigmaRationalOrder : Kˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (FractionalIdeal.count K v (spanSingleton R⁰ (x : K)))
  map_one' := by
    change FractionalIdeal.count K v (spanSingleton R⁰ (1 : K)) = 0
    rw [map_one, count_one]
  map_mul' x y := by
    change FractionalIdeal.count K v (spanSingleton R⁰ ((x : K) * (y : K))) =
      FractionalIdeal.count K v (spanSingleton R⁰ (x : K)) +
      FractionalIdeal.count K v (spanSingleton R⁰ (y : K))
    rw [map_mul]
    exact FractionalIdeal.count_mul K v
      ((Units.isUnit x).map (spanSingleton R⁰)).ne_zero
      ((Units.isUnit y).map (spanSingleton R⁰)).ne_zero

theorem sigmaRationalOrder_algebraMap (x : Kˣ) (r : R) (hx : (x : K) = algebraMap R K r) :
    (sigmaRationalOrder K v x).toAdd =
      FractionalIdeal.count K v (↑(Ideal.span {r} : Ideal R) : FractionalIdeal R⁰ K) := by
  change FractionalIdeal.count K v (spanSingleton R⁰ (x : K)) = _
  rw [hx, coeIdeal_span_singleton]

theorem sigmaRationalOrder_unit (x : Kˣ) (r : R) (hx : (x : K) = algebraMap R K r)
    (hr : IsUnit r) : (sigmaRationalOrder K v x).toAdd = 0 := by
  rw [sigmaRationalOrder_algebraMap K v x r hx, Ideal.span_singleton_eq_top.mpr hr,
    coeIdeal_top, count_one]

end Q484.Signed
