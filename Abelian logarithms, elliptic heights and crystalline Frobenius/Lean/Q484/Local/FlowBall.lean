import Q484.Local.ChartProduct

namespace Q484.Local
open scoped ENNReal NNReal

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]


theorem flowBall (a : ℕ → K) {δ M : ℝ} (hd : 0 < δ)
    (hg : ∀ n, ‖a n‖ * δ ^ n ≤ M) :
    HasFPowerSeriesOnBall (fun z : K => ∑' n : ℕ, a n * z ^ n)
      (FormalMultilinearSeries.ofScalars K a) 0 (ENNReal.ofReal δ) := by
  constructor
  · apply FormalMultilinearSeries.le_radius_of_bound (C := M)
    intro n
    simpa [max_eq_left hd.le] using hg n
  · exact ENNReal.ofReal_pos.mpr hd
  · intro z hz
    have h : ‖z‖ < δ := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right] at hz
      exact (ENNReal.ofReal_lt_ofReal_iff hd).mp hz
    simpa [FormalMultilinearSeries.ofScalars] using
      (chartAbsolute a z h hg).of_norm.hasSum

theorem padicFlowBall (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {R σ : Type*} [CommRing R] [Algebra K R]
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (X : σ → R) (w : σ → ℝ) (D : R →+ R)
    (constants : ∀ a : K, D (algebraMap K R a) = 0)
    (leib : ∀ a b, D (a * b) = D a * b + a * D b)
    {B : ℝ} (hb : 0 ≤ B)
    (dx : ∀ i, ChartBound (K := K) X w (D (X i)) (w i * B))
    (ev : R →ₐ[K] K) (hx : ∀ i, ‖ev (X i)‖ ≤ w i)
    {f : R} {s : ℝ} (hf : ChartBound (K := K) X w f s) :
    HasFPowerSeriesOnBall
      (fun z : K => ∑' n : ℕ, ev (D^[n] f) * (n.factorial : K)⁻¹ * z ^ n)
      (FormalMultilinearSeries.ofScalars K
        (fun n : ℕ => ev (D^[n] f) * (n.factorial : K)⁻¹))
      0 (ENNReal.ofReal (1 / (B * (p : ℝ) + 1))) := by
  have h := padicChartRadius p ultra X w D constants leib hb dx
  exact flowBall (fun n => ev (D^[n] f) * (n.factorial : K)⁻¹) h.1
    (h.2 ev hx f s hf 0 (by simpa using h.1)).2

end Q484.Local

