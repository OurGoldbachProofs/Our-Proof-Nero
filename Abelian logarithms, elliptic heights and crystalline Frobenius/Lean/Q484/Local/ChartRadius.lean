import Q484.Local.Iteration
import Q484.Local.Factorial

namespace Q484.Local

/-- L905. A single positive radius works for all chart points with the
prescribed generator bounds and all polynomials in these generators.
The factor p uses the coarse bound on the factorial denominator. -/
theorem padicChartRadius (p : ℕ) [Fact p.Prime]
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {R σ : Type*} [CommRing R] [Algebra K R]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (X : σ → R) (w : σ → ℝ)
    (D : R →+ R) (constants : ∀ a : K, D (algebraMap K R a) = 0)
    (leibniz : ∀ a b, D (a * b) = D a * b + a * D b)
    {B : ℝ} (hb : 0 ≤ B)
    (dx : ∀ i, ChartBound (K := K) X w (D (X i)) (w i * B)) :
    0 < 1 / (B * (p : ℝ) + 1) ∧
    ∀ (ev : R →ₐ[K] K), (∀ i, ‖ev (X i)‖ ≤ w i) →
    ∀ (f : R) (s : ℝ), ChartBound (K := K) X w f s →
    ∀ z : K, ‖z‖ < 1 / (B * (p : ℝ) + 1) →
      Summable (fun n : ℕ => ev (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n) ∧
      ∀ n : ℕ, ‖ev (D^[n] f) * (n.factorial : K)⁻¹‖ *
        (1 / (B * (p : ℝ) + 1)) ^ n ≤ s := by
  have hd : 0 < B * (p : ℝ) + 1 := by positivity
  have hr := one_div_pos.mpr hd
  have hp : 0 ≤ (p : ℝ) := by positivity
  have radius : B * (p : ℝ) * (1 / (B * (p : ℝ) + 1)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hd, one_mul]
    exact le_add_of_nonneg_right zero_le_one
  refine ⟨hr, ?_⟩
  intro ev hx f s h z hz
  refine ⟨dividedChartSummable ultra ev hx D constants leibniz hb dx h hp
    (local_inverse_factorial_le p K) z hz radius, ?_⟩
  exact degreeGaussBound (fun n => ev (D^[n] f) * (n.factorial : K)⁻¹)
    (chartBound_nonneg (fun i => (norm_nonneg _).trans (hx i)) h)
    (mul_nonneg hb hp) hr.le radius
    (dividedChartGrowth ultra ev hx D constants leibniz hb dx h
      (local_inverse_factorial_le p K))

end Q484.Local
