import Q484.Local.ChartProduct
import Q484.Geometry.LocalChart

namespace Q484.Local
open Filter Asymptotics Topology

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]

theorem flowSeriesDeriv (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (a : ℕ → K) {δ M : ℝ} (hd : 0 < δ) (hg : ∀ n, ‖a n‖ * δ ^ n ≤ M) :
    HasDerivAt (fun z : K => ∑' n : ℕ, a n * z ^ n) (a 1) 0 := by
  have hm : 0 ≤ M := (mul_nonneg (norm_nonneg _) (pow_nonneg hd.le _)).trans (hg 0)
  have h0 : (∑' n : ℕ, a n * (0 : K) ^ n) = a 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      rw [zero_pow hn, mul_zero]
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine isLittleO_iff.mpr fun ε hε => ?_
  have ht : Tendsto (fun z : K => M * ‖z‖ / δ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := M)).mul
      (continuous_norm.tendsto (0 : K))).div_const (δ ^ 2)
  filter_upwards [ht.eventually (gt_mem_nhds hε),
    Metric.ball_mem_nhds (0 : K) hd] with z hz hz'
  have hzd : ‖z‖ < δ := by simpa [Metric.mem_ball] using hz'
  have tail := taylorGaussTail ultra a (fun n => z ^ n) (fun n => n) 1
    (Finset.range 2) (fun _ h => Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    hm (norm_nonneg _) hzd hg (fun n => (norm_pow z n).le)
    (chartAbsolute a z hzd hg).of_norm.hasSum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, mul_one,
    zero_add, pow_one] at tail
  simp only [zero_add, h0, smul_eq_mul]
  rw [sub_sub, mul_comm z, norm_sub_rev]
  refine tail.trans ?_
  calc
    _ = (M * ‖z‖ / δ ^ 2) * ‖z‖ := by rw [div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt hz) (norm_nonneg _)

variable {R σ : Type*} [CommRing R] [Algebra K R]

/-- Along any one invariant derivation, the coordinate velocity is the
evaluation of its action on the chosen regular coordinate. -/
theorem flowCoordinateDeriv (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (X : σ → R) (w : σ → ℝ)
    (D : R →+ R) (constants : ∀ a : K, D (algebraMap K R a) = 0)
    (leib : ∀ a b, D (a * b) = D a * b + a * D b)
    {B : ℝ} (hb : 0 ≤ B)
    (dx : ∀ i, ChartBound (K := K) X w (D (X i)) (w i * B))
    (ev : R →ₐ[K] K) (hx : ∀ i, ‖ev (X i)‖ ≤ w i) (i : σ) :
    HasDerivAt (fun z : K => ∑' n : ℕ,
      ev (D^[n] (X i)) * (n.factorial : K)⁻¹ * z ^ n) (ev (D (X i))) 0 := by
  have h := padicChartRadius p ultra X w D constants leib hb dx
  have hg := (h.2 ev hx (X i) (w i) (.gen i) 0 (by simpa using h.1)).2
  simpa using flowSeriesDeriv ultra
    (fun n => ev (D^[n] (X i)) * (n.factorial : K)⁻¹) h.1 hg

/-- The normalization used in Geometry.LocalChart follows along rays.
Only the eventual orbit identity is needed for each ray. -/
theorem flowParameterLimit [CharZero K] [Fintype σ]
    {P : Type*} [AddCommGroup P] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hp : 0 < p) (hc : ‖(p : K)‖ < 1)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (X : σ → R) (w : σ → ℝ)
    (ev : R →ₐ[K] K) (hx : ∀ i, ‖ev (X i)‖ ≤ w i) (h0 : ∀ i, ev (X i) = 0)
    (t : P → σ → K) (x : P) (v : σ → K) (n : ℕ) (hn : 0 < n)
    (D : ℕ → R →+ R) (constants : ∀ m (a : K), D m (algebraMap K R a) = 0)
    (leib : ∀ m a b, D m (a * b) = D m a * b + a * D m b)
    (bounded : ∀ m, ∃ B : ℝ, 0 ≤ B ∧
      ∀ i, ChartBound (K := K) X w (D m (X i)) (w i * B))
    (velocity : ∀ m i, ev (D m (X i)) = ((m*n) • v) i)
    (orbit : ∀ m : ℕ, 0 < m → ∀ᶠ k : ℕ in atTop, ∀ i,
      (∑' j : ℕ, ev ((D m)^[j] (X i)) * (j.factorial : K)⁻¹ * ((p : K)^k)^j) =
        t ((p^k) • ((m*n) • x)) i) :
    Q484.Geometry.ParameterLimit (K := K) p t x v := by
  apply Q484.Geometry.parameterLimit_of_curve p hp hc t x v n hn
  intro m hm
  obtain ⟨B, hb, dx⟩ := bounded m
  refine ⟨fun z i => ∑' j : ℕ, ev ((D m)^[j] (X i)) * (j.factorial : K)⁻¹ * z ^ j,
    ?_, ?_, ?_⟩
  · funext i
    dsimp only
    rw [tsum_eq_single 0]
    · simp [h0]
    · intro j hj
      rw [zero_pow hj, mul_zero]
  · apply hasDerivAt_pi.mpr
    intro i
    rw [← velocity m i]
    exact flowCoordinateDeriv p ultra X w (D m) (constants m) (leib m) hb dx ev hx i
  · filter_upwards [orbit m hm] with k hk
    exact funext hk

end Q484.Local

