import Q484.Height.BernardiSeriesAdd

namespace Q484.Height
open PowerSeries Q484.Signed

variable {K : Type*} [Field K]

theorem bernardi_correction_curv (E : PowerSeries K) (c : K)
    (ode : derivative E = C (2*c) * X * E) :
    sigmaCurv E = C (2*c) * E^2 := by
  unfold sigmaCurv
  rw [ode, Derivation.leibniz, Derivation.leibniz, derivative_C, derivative_X, ode]
  simp only [smul_eq_mul]
  ring

theorem bernardi_corrected_addition (σ E : PowerSeries K) (c u v : K)
    (ode : derivative E = C (2*c) * X * E)
    (para : rescale (u+v) E * rescale (u-v) E = (rescale u E)^2 * (rescale v E)^2)
    (addition : rescale (u+v) σ * rescale (u-v) σ =
      (rescale v σ)^2 * rescale u (sigmaCurv σ) - (rescale u σ)^2 * rescale v (sigmaCurv σ)) :
    rescale (u+v) (E * σ) * rescale (u-v) (E * σ) =
      (rescale v (E * σ))^2 * rescale u (sigmaCurv (E * σ)) -
      (rescale u (E * σ))^2 * rescale v (sigmaCurv (E * σ)) := by
  rw [map_mul, map_mul, mul_mul_mul_comm, para, addition, sigmaCurv_mul,
    bernardi_correction_curv E c ode]
  have hc (a b : K) : rescale a (C b) = C b := by
    ext i
    rw [coeff_rescale, coeff_C]
    cases i <;> simp
  simp only [map_mul, map_add, map_pow, hc]
  ring

theorem bernardi_correction_fw {F : Type*} [NormedField F] (σ E : PowerSeries F) (c u v : F)
    (ode : derivative E = C (2*c) * X * E)
    (para : rescale (u+v) E * rescale (u-v) E = (rescale u E)^2 * (rescale v E)^2)
    (odd : ∀ n : ℕ, Even n → coeff n σ = 0) (norm : coeff 1 σ = 1)
    (fw : ReciprocalFactor σ u v) :
    rescale (u+v) (E * σ) * rescale (u-v) (E * σ) =
      (rescale v (E * σ))^2 * rescale u (sigmaCurv (E * σ)) -
      (rescale u (E * σ))^2 * rescale v (sigmaCurv (E * σ)) :=
  bernardi_corrected_addition σ E c u v ode para (bernardiTaylor_fw σ u v odd norm fw)

end Q484.Height
