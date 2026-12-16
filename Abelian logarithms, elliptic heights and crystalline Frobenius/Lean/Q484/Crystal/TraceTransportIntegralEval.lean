import Q484.Crystal.TraceTransportEvaluate
import Q484.Crystal.TraceTransportRamified

namespace Q484.Crystal
open MvPowerSeries
variable {σ R K : Type*} [Fintype σ] [CommRing R] [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (t : σ → K) (ht : ∀ i, ‖t i‖ < 1)

include hf ht in
theorem trace_integral_eval_summable (x : MvPowerSeries σ R) :
    Summable (traceTransportTerm t (MvPowerSeries.map f x)) := by
  classical
  have hr : ∃ r : ℝ, r < 1 ∧ ∀ i, ‖t i‖ ≤ r := by
    cases isEmpty_or_nonempty σ with
    | inl h => exact ⟨0,zero_lt_one,fun i => isEmptyElim i⟩
    | inr h =>
      obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖t i‖)
        Finset.univ_nonempty
      exact ⟨‖t j‖,ht j,fun i => hj i (Finset.mem_univ i)⟩
  obtain ⟨r,h₁,h₂⟩ := hr
  refine trace_transport_summable 1 _ (fun d => ?_) t r h₁ h₂
  rw [coeff_map]
  exact (hf _).trans (le_max_left _ _)

omit [Fintype σ] [CompleteSpace K] in
include hf ht in
theorem trace_integral_eval_bound (x : MvPowerSeries σ R) :
    ‖traceTransportValue t (MvPowerSeries.map f x)‖ ≤ 1 := by
  unfold traceTransportValue
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro d
  unfold traceTransportTerm
  rw [norm_mul, coeff_map]
  have hm := trace_transport_monomial_norm t 1 (fun i => (ht i).le) d
  rw [one_pow] at hm
  exact (mul_le_of_le_one_right (norm_nonneg _) hm).trans (hf _)

noncomputable def traceIntegralEval : MvPowerSeries σ R →+* traceTransportBall K where
  toFun x := ⟨traceTransportValue t (MvPowerSeries.map f x),trace_integral_eval_bound f hf t ht x⟩
  map_one' := by
    apply Subtype.ext
    change traceTransportValue t (MvPowerSeries.map f 1) = 1
    rw [map_one]
    simpa only [traceTransportValue,map_one] using (trace_transport_constant_sum (1 : K) t).tsum_eq
  map_zero' := by
    apply Subtype.ext
    change traceTransportValue t (MvPowerSeries.map f 0) = 0
    rw [map_zero]
    simpa only [traceTransportValue,map_zero] using (trace_transport_constant_sum (0 : K) t).tsum_eq
  map_mul' x y := by
    apply Subtype.ext
    change traceTransportValue t (MvPowerSeries.map f (x*y)) =
      traceTransportValue t (MvPowerSeries.map f x) * traceTransportValue t (MvPowerSeries.map f y)
    rw [map_mul]
    exact (trace_transport_mul t _ _ (trace_integral_eval_summable f hf t ht x)
      (trace_integral_eval_summable f hf t ht y)).tsum_eq
  map_add' x y := by
    apply Subtype.ext
    change traceTransportValue t (MvPowerSeries.map f (x+y)) =
      traceTransportValue t (MvPowerSeries.map f x) + traceTransportValue t (MvPowerSeries.map f y)
    unfold traceTransportValue
    apply HasSum.tsum_eq
    refine ((trace_integral_eval_summable f hf t ht x).hasSum.add
      (trace_integral_eval_summable f hf t ht y).hasSum).congr_fun ?_
    intro d
    simp only [traceTransportTerm, map_add, add_mul]

theorem trace_integral_eval_coe (x : MvPowerSeries σ R) :
    (traceIntegralEval f hf t ht x : K) = traceTransportValue t (MvPowerSeries.map f x) := rfl

end Q484.Crystal

