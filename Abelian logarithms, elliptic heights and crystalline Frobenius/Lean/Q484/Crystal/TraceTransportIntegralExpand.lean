import Q484.Crystal.TraceTransportIntegralEval

namespace Q484.Crystal
open MvPowerSeries
variable {σ K : Type*} [Fintype σ] [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

theorem trace_transport_integral_expand (q : ℕ) (hq : q ≠ 0)
    (t : σ → K) (r : ℝ) (hr : r < 1) (ht : ∀ i, ‖t i‖ ≤ r)
    (x : MvPowerSeries σ K) (hx : ∀ d, ‖coeff d x‖ ≤ 1) :
    traceTransportValue t (expand q hq x) = traceTransportValue (fun i => t i ^ q) x := by
  have ht' (i : σ) : ‖t i ^ q‖ ≤ r := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) ((ht i).trans hr.le) hq).trans (ht i)
  exact (trace_transport_expand_sum q hq t x
    (trace_transport_summable q x (fun d => (hx d).trans (le_max_left _ _)) _ r hr ht')).tsum_eq

theorem trace_integral_eval_pow_lt (t : σ → K) (ht : ∀ i, ‖t i‖ < 1)
    (q : ℕ) (hq : q ≠ 0) (i : σ) : ‖t i ^ q‖ < 1 := by
  rw [norm_pow]
  exact lt_of_le_of_lt (pow_le_of_le_one (norm_nonneg _) (ht i).le hq) (ht i)


theorem trace_integral_eval_expand {R : Type*} [CommRing R]
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (t : σ → K) (ht : ∀ i, ‖t i‖ < 1)
    (q : ℕ) (hq : q ≠ 0) (x : MvPowerSeries σ R) :
    traceIntegralEval f hf t ht (expand q hq x) =
      traceIntegralEval f hf (fun i => t i ^ q) (trace_integral_eval_pow_lt t ht q hq) x := by
  apply Subtype.ext
  rw [trace_integral_eval_coe,trace_integral_eval_coe,MvPowerSeries.map_expand]
  exact (trace_transport_expand_sum q hq t (MvPowerSeries.map f x)
    (trace_integral_eval_summable f hf _ (trace_integral_eval_pow_lt t ht q hq) x)).tsum_eq

end Q484.Crystal
