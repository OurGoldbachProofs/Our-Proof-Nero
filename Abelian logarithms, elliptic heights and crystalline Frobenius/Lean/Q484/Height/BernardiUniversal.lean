import Q484.Height.BernardiNaturality

namespace Q484.Height
open PowerSeries

theorem bernardi_universal_rat (σ : PowerSeries ℚ)
    (fw : ∀ a b : ℂ, ReciprocalFactor (PowerSeries.map (algebraMap ℚ ℂ) σ) a b)
    (u v : ℚ) : ReciprocalFactor σ u v :=
  (reciprocalFactor_map_iff (algebraMap ℚ ℂ) σ u v).mp (fw _ _)

private theorem bernardi_eval_ext
    (A B : PowerSeries (PowerSeries (MvPolynomial (Fin 2) ℚ)))
    (h : ∀ t : Fin 2 → ℚ, PowerSeries.map (PowerSeries.map (MvPolynomial.eval t)) A =
      PowerSeries.map (PowerSeries.map (MvPolynomial.eval t)) B) : A = B := by
  ext i j : 2
  apply MvPolynomial.funext
  intro t
  have he := congrArg (fun F : PowerSeries (PowerSeries ℚ) => coeff j (coeff i F)) (h t)
  simpa only [coeff_map] using he

/- Each coefficient of the two-variable Taylor identity is a polynomial
in the two shifts. Rational specializations determine it before any
extension of scalars. No embedding of the target field into ℂ is used. -/
theorem bernardi_universal {K : Type*} [Field K] [CharZero K] (σ : PowerSeries ℚ)
    (fw : ∀ a b : ℂ, ReciprocalFactor (PowerSeries.map (algebraMap ℚ ℂ) σ) a b)
    (u v : K) : ReciprocalFactor (PowerSeries.map (algebraMap ℚ K) σ) u v := by
  let S : PowerSeries (MvPolynomial (Fin 2) ℚ) := PowerSeries.map MvPolynomial.C σ
  have gen : ReciprocalFactor S (MvPolynomial.X 0) (MvPolynomial.X 1) := by
    apply bernardi_eval_ext (reciprocalLeft S (MvPolynomial.X 0) (MvPolynomial.X 1))
      (reciprocalRight S (MvPolynomial.X 0) (MvPolynomial.X 1))
    intro t
    apply (reciprocalFactor_map_eq_iff (MvPolynomial.eval t) S _ _).mpr
    have e : PowerSeries.map (MvPolynomial.eval t) S = σ := by
      ext n
      simp [S, coeff_map]
    rw [e]
    exact bernardi_universal_rat σ fw _ _
  let f := MvPolynomial.eval₂Hom (algebraMap ℚ K) ![u, v]
  have e : PowerSeries.map f S = PowerSeries.map (algebraMap ℚ K) σ := by
    ext n
    simp [f, S, coeff_map]
  have h := reciprocalFactor_map f S _ _ gen
  rw [e] at h
  simpa [f] using h

end Q484.Height
