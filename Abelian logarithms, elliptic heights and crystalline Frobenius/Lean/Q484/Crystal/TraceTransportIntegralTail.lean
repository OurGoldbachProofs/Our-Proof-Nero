import Q484.Crystal.TraceTransportEvaluate
import Q484.Crystal.TraceTransportFixed

namespace Q484.Crystal
open MvPowerSeries

theorem trace_transport_integral_tail {σ K : Type*} [Fintype σ] [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (u : σ → K) (r : ℝ) (h0 : 0 ≤ r)
    (hr : r < 1) (hu : ∀ i, ‖u i‖ ≤ r) (x : MvPowerSeries σ K)
    (hx : ∀ d, ‖coeff d x‖ ≤ 1) :
    ‖traceTransportValue u x - constantCoeff x‖ ≤ r := by
  have hs := trace_transport_summable 1 x (fun d => (hx d).trans (le_max_left _ _)) u r hr hu
  have h : HasSum (traceTransportTerm u (x - C (constantCoeff x)))
      (traceTransportValue u x - constantCoeff x) := by
    refine (hs.hasSum.sub (trace_transport_constant_sum (constantCoeff x) u)).congr_fun ?_
    intro d
    simp only [traceTransportTerm,map_sub,sub_mul]
  rw [← h.tsum_eq]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro d
  unfold traceTransportTerm
  by_cases hd : d = 0
  · subst d
    rw [coeff_zero_eq_constantCoeff,map_sub,constantCoeff_C,sub_self,zero_mul,norm_zero]
    exact h0
  rw [map_sub,coeff_C_of_ne_zero hd,sub_zero,norm_mul]
  have hn : d.degree ≠ 0 := fun e => hd (trace_transport_degree_zero e)
  exact (mul_le_mul (hx d) (trace_transport_monomial_norm u r hu d)
    (norm_nonneg _) zero_le_one).trans (by rw [one_mul]; exact pow_le_of_le_one h0 hr.le hn)

end Q484.Crystal
