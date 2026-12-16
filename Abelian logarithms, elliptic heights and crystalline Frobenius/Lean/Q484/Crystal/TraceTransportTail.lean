import Q484.Crystal.TraceTransportSummable
import Q484.Crystal.TraceTransportMul
import Q484.Crystal.TraceTransportMatrix

namespace Q484.Crystal
open MvPowerSeries

theorem trace_transport_degree_radius (r : ℝ) (h0 : 0 ≤ r) (hr : r ≤ 1/2)
    (n : ℕ) : (n : ℝ) * r^n ≤ r := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    calc
      ((n+1 : ℕ) : ℝ) * r^(n+1) = (((n : ℝ)+1)*r) * r^n := by
        rw [pow_succ,Nat.cast_add,Nat.cast_one]
        ring
      _ ≤ (n : ℝ) * r^n := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg h0 n)
        calc
          ((n : ℝ)+1)*r ≤ ((n : ℝ)+1)*(1/2) :=
            mul_le_mul_of_nonneg_left hr (by positivity)
          _ ≤ n := by linarith
      _ ≤ r := ih

variable {σ K : Type*} [NormedField K] [IsUltrametricDist K]

theorem trace_transport_tail (q : ℕ) (hq : 1 ≤ q) (f : MvPowerSeries σ K)
    (hz : constantCoeff f = 0)
    (hf : ∀ d, ‖coeff d f‖ ≤ max 1 ((q : ℝ)*d.degree))
    (t : σ → K) (r : ℝ) (h0 : 0 ≤ r) (hr : r ≤ 1/2) (ht : ∀ i, ‖t i‖ ≤ r) :
    ‖∑' d, traceTransportTerm t f d‖ ≤ (q : ℝ)*r := by
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro d
  unfold traceTransportTerm
  by_cases hd : d.degree = 0
  · rw [Finsupp.degree_eq_zero_iff] at hd
    rw [hd,coeff_zero_eq_constantCoeff,hz,zero_mul,norm_zero]
    positivity
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hd' : (1 : ℝ) ≤ d.degree := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  have hc := hf d
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le hq' hd')] at hc
  rw [norm_mul]
  calc
    _ ≤ ((q : ℝ)*d.degree)*r^d.degree :=
      mul_le_mul hc (trace_transport_monomial_norm t r ht d) (norm_nonneg _) (by positivity)
    _ ≤ (q : ℝ)*r := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (trace_transport_degree_radius r h0 hr _) (by positivity)

theorem trace_transport_tail_hasSum [Fintype σ] [CompleteSpace K]
    (q : ℕ) (hq : 1 ≤ q) (f : MvPowerSeries σ K)
    (hz : constantCoeff f = 0)
    (hf : ∀ d, ‖coeff d f‖ ≤ max 1 ((q : ℝ)*d.degree))
    (t : σ → K) (r : ℝ) (h0 : 0 ≤ r) (hr : r ≤ 1/2) (ht : ∀ i, ‖t i‖ ≤ r) :
    ∃ a : K, HasSum (traceTransportTerm t f) a ∧ ‖a‖ ≤ (q : ℝ)*r := by
  have hs : Summable (traceTransportTerm t f) :=
    trace_transport_summable q f hf t r (by linarith) ht
  exact ⟨_,hs.hasSum,trace_transport_tail q hq f hz hf t r h0 hr ht⟩

theorem trace_transport_tail_sub_constant [Fintype σ] [CompleteSpace K]
    (q : ℕ) (hq : 1 ≤ q) (f : MvPowerSeries σ K)
    (hf : ∀ d, ‖coeff d f‖ ≤ max 1 ((q : ℝ)*d.degree))
    (t : σ → K) (r : ℝ) (h0 : 0 ≤ r) (hr : r ≤ 1/2) (ht : ∀ i, ‖t i‖ ≤ r) :
    ‖(∑' d, traceTransportTerm t f d) - constantCoeff f‖ ≤ (q : ℝ)*r := by
  have hs : Summable (traceTransportTerm t f) :=
    trace_transport_summable q f hf t r (by linarith) ht
  have hs' : HasSum (traceTransportTerm t (f-C (constantCoeff f)))
      ((∑' d, traceTransportTerm t f d) - constantCoeff f) := by
    refine (hs.hasSum.sub (trace_transport_constant_sum (constantCoeff f) t)).congr_fun ?_
    intro d
    simp only [traceTransportTerm,map_sub,sub_mul]
  rw [← hs'.tsum_eq]
  refine trace_transport_tail q hq _ (by simp) ?_ t r h0 hr ht
  intro d
  by_cases hd : d = 0
  · subst d
    rw [coeff_zero_eq_constantCoeff,map_sub,constantCoeff_C,sub_self,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  · rw [map_sub,coeff_C_of_ne_zero hd,sub_zero]
    exact hf d

end Q484.Crystal
