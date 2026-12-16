import Q484.Crystal.TraceTransportIntegralEval
import Q484.Crystal.TraceTransportIntegralTail

namespace Q484.Crystal
open MvPowerSeries
variable {σ R K : Type*} [Fintype σ] [CommRing R] [NormedField K]
  [CompleteSpace K] [IsUltrametricDist K]

theorem trace_transport_integral_small (t : σ → K) (p : ℕ) (hp : 1 < (p : ℝ))
    (b : ℝ) (hb : 0 < b) (ht : ∀ i, ‖t i‖ ≤ (p : ℝ)^(-b))
    (q : ℕ) (hq : 1 < q) (n : ℕ) : ∀ i, ‖t i^(q^n)‖ < 1 := by
  intro i
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) ((ht i).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg hp (neg_lt_zero.mpr hb))) (pow_ne_zero _ (by omega))

private theorem trace_ball_mem_pow (x y : traceTransportBall K) (n : ℕ)
    (hy : 0 < ‖(y : K)‖) (hx : ‖(x : K)‖ ≤ ‖(y : K)‖^n) :
    x ∈ Ideal.span {y} ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have pos := pow_pos hy n
  rw [← norm_pow] at pos hx
  have h : (x : K) / (y : K)^n ∈ traceTransportBall K := by
    change ‖(x : K) / (y : K)^n‖ ≤ 1
    rw [norm_div, div_le_one pos]
    exact hx
  refine ⟨⟨_, h⟩, ?_⟩
  apply Subtype.ext
  change (x : K) = (y : K)^n * ((x : K) / (y : K)^n)
  rw [mul_comm, div_mul_cancel₀ _ (norm_pos_iff.mp pos)]

theorem trace_transport_integral_close (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (t : σ → K) (p : ℕ) (hp : 1 < (p : ℝ)) (hπ : ‖(p : K)‖ = 1/(p : ℝ))
    (b : ℝ) (hb : 0 < b) (ht : ∀ i, ‖t i‖ ≤ (p : ℝ)^(-b))
    (q : ℕ) (hq : 1 < q) (n : ℕ) (x : MvPowerSeries σ R) :
    (⟨f (constantCoeff x), hf _⟩ : traceTransportBall K) -
      traceIntegralEval f hf (fun i => t i^(q^n))
        (trace_transport_integral_small t p hp b hb ht q hq n) x ∈
      Ideal.span {(p : traceTransportBall K)} ^ ⌊b*(q : ℝ)^n⌋₊ := by
  by_cases hz : ⌊b*(q : ℝ)^n⌋₊ = 0
  · simp [hz]
  have pos : 0 < 1/(p : ℝ) := one_div_pos.mpr (zero_lt_one.trans hp)
  have he : ‖((p : traceTransportBall K) : K)‖ = 1/(p : ℝ) := by
    change ‖(traceTransportBall K).subtype (p : traceTransportBall K)‖ = _
    rw [map_natCast, hπ]
  apply trace_ball_mem_pow _ (p : traceTransportBall K) _ (by rw [he]; exact pos)
  rw [he]
  change ‖f (constantCoeff x) - traceTransportValue (fun i => t i^(q^n))
    (MvPowerSeries.map f x)‖ ≤ _
  rw [norm_sub_rev, ← constantCoeff_map]
  apply trace_transport_integral_tail _ _ (pow_pos pos _).le
    (pow_lt_one₀ pos.le ((div_lt_iff₀ (zero_lt_one.trans hp)).mpr (by simpa using hp)) hz)
    (fun i => trace_transport_ramified_norm _ _ _ hp hb (ht i) q n)
  intro d
  rw [coeff_map]
  exact hf _

end Q484.Crystal

