import Mathlib
open Filter Topology
namespace GapsApp

theorem cyclic_shift_log (N : ℕ) (D : ℕ → ℕ)
    (h : Tendsto (fun n : ℕ => (D n : ℝ) / Real.log n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (D (n + N) : ℝ) / Real.log n) atTop (𝓝 1) := by
  have hratio : Tendsto (fun n : ℕ => ((n + N : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have aux : Tendsto (fun n : ℕ => (1 : ℝ) + N / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at aux
    apply aux.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [add_div, ne_of_gt hn]
  have hlog : Tendsto (fun n : ℕ => Real.log ((n + N : ℕ) : ℝ) / Real.log n) atTop (𝓝 1) := by
    have aux := (hratio.log one_ne_zero).div_atTop (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    have aux' := aux.add_const 1
    rw [zero_add] at aux'
    apply aux'.congr'
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    simp only [Function.comp_apply]
    rw [Real.log_div (by positivity) (by positivity)]
    have := (Real.log_pos hn').ne'
    field_simp
    <;> ring
  have aux := (h.comp (tendsto_add_atTop_nat N)).mul hlog
  rw [one_mul] at aux
  apply aux.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  simp only [Function.comp_apply]
  have hn' : 1 < ((n + N : ℕ) : ℝ) := by exact_mod_cast (show 1 < n+N by omega)
  rw [div_mul_div_cancel₀ (Real.log_pos hn').ne']
#print axioms cyclic_shift_log
end GapsApp
