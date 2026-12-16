import Q484.Local.GeneratedRadius

namespace Q484.Local

variable {K : Type*} [NormedField K]

/-- The weighted closed chart is preserved by each convergent translation. -/
theorem chartSeriesStable (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (a : ℕ → K) (z : K) {δ s : ℝ} (hz : ‖z‖ ≤ δ)
    (hs : Summable (fun n : ℕ => a n * z ^ n))
    (h : ∀ n : ℕ, ‖a n‖ * δ ^ n ≤ s) :
    ‖∑' n : ℕ, a n * z ^ n‖ ≤ s := by
  have h0 : 0 ≤ s := by simpa using (norm_nonneg (a 0)).trans (by simpa using h 0 : ‖a 0‖ ≤ s)
  apply le_of_tendsto hs.hasSum.norm
  apply Filter.Eventually.of_forall
  intro u
  change ‖∑ n ∈ u, a n * z ^ n‖ ≤ s
  induction u using Finset.induction_on with
  | empty => simpa using h0
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi]
    refine (ultra _ _).trans (max_le ?_ ih)
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hz i) (norm_nonneg _)).trans (h i)

theorem chartGeneratorStable (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {R σ : Type*} [CommRing R] [Algebra K R]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (X : σ → R) (w : σ → ℝ)
    (D : R →+ R) (constants : ∀ a : K, D (algebraMap K R a) = 0)
    (leib : ∀ a b, D (a * b) = D a * b + a * D b)
    {B : ℝ} (hb : 0 ≤ B)
    (dx : ∀ i, ChartBound (K := K) X w (D (X i)) (w i * B))
    (ev : R →ₐ[K] K) (hx : ∀ i, ‖ev (X i)‖ ≤ w i)
    (z : K) (hz : ‖z‖ < 1 / (B * (p : ℝ) + 1)) (i : σ) :
    ‖∑' n : ℕ, ev (D^[n] (X i)) * (n.factorial : K)⁻¹ * z ^ n‖ ≤ w i := by
  obtain ⟨hs, h⟩ := (padicChartRadius p ultra X w D constants leib hb dx).2
    ev hx (X i) (w i) (.gen i) z hz
  exact chartSeriesStable ultra (fun n => ev (D^[n] (X i)) * (n.factorial : K)⁻¹)
    z hz.le hs h

end Q484.Local
