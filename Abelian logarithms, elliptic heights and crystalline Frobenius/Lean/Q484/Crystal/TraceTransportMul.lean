import Mathlib

namespace Q484.Crystal

variable {σ K : Type*} [NormedField K]

noncomputable def traceTransportTerm (t : σ → K) (f : MvPowerSeries σ K)
    (d : σ →₀ ℕ) : K :=
  MvPowerSeries.coeff d f * d.prod (fun i n => t i ^ n)

theorem trace_transport_term_mul [DecidableEq σ] (t : σ → K) (f g : MvPowerSeries σ K)
    (d : σ →₀ ℕ) :
    traceTransportTerm t (f*g) d = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
      traceTransportTerm t f p.1 * traceTransportTerm t g p.2 := by
  unfold traceTransportTerm
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have h : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← h, Finsupp.prod_add_index' (fun i => pow_zero (t i)) (fun i => pow_add (t i))]
  ring

theorem trace_transport_mul [IsUltrametricDist K] (t : σ → K) (f g : MvPowerSeries σ K)
    (hf : Summable (traceTransportTerm t f)) (hg : Summable (traceTransportTerm t g)) :
    HasSum (traceTransportTerm t (f*g))
      ((∑' d, traceTransportTerm t f d) * (∑' d, traceTransportTerm t g d)) := by
  classical
  have : NonarchimedeanRing K :=
    { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  have hfg := hf.mul_of_nonarchimedean hg
  rw [hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hfg]
  rw [show traceTransportTerm t (f*g) = _ from funext (trace_transport_term_mul t f g)]
  exact (summable_sum_mul_antidiagonal_of_summable_mul hfg).hasSum

end Q484.Crystal


