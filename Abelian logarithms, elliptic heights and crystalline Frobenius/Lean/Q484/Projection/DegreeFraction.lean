import Q484.Projection.Degree
import Q484.Projection.TraceTower

open MvPolynomial

namespace Q484.Projection
noncomputable section
set_option maxHeartbeats 800000

private theorem fractionOfQuotients {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    (f : R →+* K) (hinj : Function.Injective f)
    (hs : ∀ z : K, ∃ p q : R, z = f p / f q) : ChartFraction f := by
  let _ : Algebra R K := f.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hinj
  apply IsFractionRing.of_field
  exact hs

variable (k : Type*) [Field k] {σ : Type*} [DecidableEq σ]

theorem chartFraction_aeval (j : σ) :
    ChartFraction (aeval (R := k) (chartVar k j)).toRingHom := by
  let T := aeval (R := k) (chartVar k j)
  let e := algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
  have he (f : MvPolynomial σ k) : ∃ p q : MvPolynomial σ k, e f = T p / T q := by
    obtain ⟨n, p, _, _, hp⟩ := chartClear j f
    refine ⟨p, X j ^ n, ?_⟩
    have hx : T (X j) = (e (X j))⁻¹ := by simp [T, e, chartVar]
    rw [map_pow, hx, inv_pow, div_inv_eq_mul, mul_comm]
    exact hp.symm
  apply fractionOfQuotients _ (chart_aeval_injective (k := k) j)
  intro z
  obtain ⟨f, g, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ k) z
  obtain ⟨p, q, hp⟩ := he f
  obtain ⟨a, b, ha⟩ := he g
  refine ⟨p * b, q * a, ?_⟩
  change e f / e g = T (p * b) / T (q * a)
  rw [hp, ha, map_mul, map_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

omit [DecidableEq σ] in
theorem chartFraction_standard :
    ChartFraction (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))) := by
  apply fractionOfQuotients _ (IsFractionRing.injective _ _)
  intro z
  obtain ⟨f, g, _, h⟩ := IsFractionRing.div_surjective (MvPolynomial σ k) z
  exact ⟨f, g, h.symm⟩

variable {k} {L : Type*} [Field L] [Algebra (FractionRing (MvPolynomial σ k)) L]
  [FiniteDimensional (FractionRing (MvPolynomial σ k)) L]

theorem traceDegreeTwoCharts (j : σ) (m n : ℕ) (b x : L)
    (hb : ChartIntegral (aeval (R := k) (chartVar k j)).toRingHom b)
    (hx : ChartIntegral (aeval (R := k) (chartVar k j)).toRingHom x)
    (hb' : ChartIntegral (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))
      (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X j) ^ m • b))
    (hx' : ChartIntegral (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))
      (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X j) ^ n • x)) :
    ∃ p : MvPolynomial σ k, aeval (chartVar k j) p =
      Algebra.trace (FractionRing (MvPolynomial σ k)) L (b * x) ∧ p.totalDegree ≤ m + n := by
  obtain ⟨p, q, hp, hq⟩ := traceTwoCharts_mul _ _ (chartFraction_aeval k j)
    (chartFraction_standard k) (algebraMap (MvPolynomial σ k) _ (X j)) m n b x hb hx hb' hx'
  exact ⟨p, hp, totalDegree_le_of_chart j p q (m + n) hq⟩

end
end Q484.Projection
