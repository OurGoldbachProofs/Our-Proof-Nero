import Mathlib

namespace Q484.Crystal
open Filter Topology

variable {σ K : Type*} [NormedField K]

theorem trace_transport_monomial_norm (t : σ → K) (r : ℝ) (ht : ∀ i, ‖t i‖ ≤ r)
    (d : σ →₀ ℕ) : ‖d.prod (fun i n => t i ^ n)‖ ≤ r ^ d.degree := by
  change ‖∏ i ∈ d.support, t i ^ d i‖ ≤ r ^ d.degree
  rw [norm_prod,Finsupp.degree_apply,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (ht i) _

theorem trace_transport_degree [Finite σ] :
    Tendsto (fun d : σ →₀ ℕ => d.degree) cofinite atTop := by
  apply tendsto_atTop.2
  intro n
  apply eventually_cofinite.mpr
  simpa only [not_le] using (Finsupp.finite_of_degree_lt (σ := σ) n)

theorem trace_transport_summable [Fintype σ] [CompleteSpace K] [IsUltrametricDist K]
    (q : ℕ) (f : MvPowerSeries σ K)
    (hf : ∀ d, ‖MvPowerSeries.coeff d f‖ ≤ max 1 ((q : ℝ)*d.degree))
    (t : σ → K) (r : ℝ) (hr : r < 1) (ht : ∀ i, ‖t i‖ ≤ r) :
    Summable (fun d : σ →₀ ℕ => MvPowerSeries.coeff d f * d.prod (fun i n => t i ^ n)) := by
  let R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have hR' : R < 1 := max_lt hr zero_lt_one
  have hlim : Tendsto (fun n : ℕ => (1 + (q : ℝ)*n)*R^n) atTop (𝓝 0) := by
    simpa only [add_mul,one_mul,mul_assoc,mul_zero,add_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hR hR').add
        ((tendsto_self_mul_const_pow_of_lt_one hR hR').const_mul (q : ℝ))
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (hlim.comp (trace_transport_degree (σ := σ)))
  intro d
  change ‖MvPowerSeries.coeff d f * d.prod (fun i n => t i ^ n)‖ ≤
    (1 + (q : ℝ)*d.degree)*R^d.degree
  rw [norm_mul]
  apply mul_le_mul _ (trace_transport_monomial_norm t R
    (fun i => (ht i).trans (le_max_left _ _)) d) (norm_nonneg _) (by positivity)
  exact (hf d).trans (max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left zero_le_one))

end Q484.Crystal
