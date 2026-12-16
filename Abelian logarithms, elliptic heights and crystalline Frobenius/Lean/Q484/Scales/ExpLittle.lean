import Mathlib

namespace Q484.Scales

open Filter Asymptotics

theorem exp_little {F G : ℕ → ℝ}
    (hf : ∀ᶠ i in atTop, 0 < F i) (hg : Tendsto G atTop atTop)
    (h : (fun i => Real.log (F i)) =o[atTop] (fun i => Real.log (G i)))
    (c : ℝ) {a : ℝ} (ha : 0 < a) :
    (fun i => F i ^ c) =o[atTop] (fun i => G i ^ a) := by
  refine isLittleO_iff.2 fun ε hε => ?_
  have hc : 0 < |c| + 1 := by positivity
  have hl : Tendsto (fun i => Real.log (G i)) atTop atTop :=
    Real.tendsto_log_atTop.comp hg
  filter_upwards [hf, hg.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop (-Real.log ε / (a / 2))),
    h.def (show 0 < (a / 2) / (|c| + 1) by positivity)] with i hi hG hεi hFi
  have hGi : 0 < G i := zero_lt_one.trans_le hG
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hG)] at hFi
  have hbound : Real.log (F i) * c ≤ a / 2 * Real.log (G i) := by
    calc
      _ ≤ |Real.log (F i) * c| := le_abs_self _
      _ = |Real.log (F i)| * |c| := abs_mul _ _
      _ ≤ |Real.log (F i)| * (|c| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ ≤ a / 2 * Real.log (G i) := by
        apply (le_div_iff₀ hc).mp
        rwa [div_mul_eq_mul_div] at hFi
  have ht := (div_le_iff₀ (half_pos ha)).mp hεi
  simp only [Real.norm_eq_abs, Real.rpow_def_of_pos hi, Real.rpow_def_of_pos hGi,
    abs_of_pos (Real.exp_pos _)]
  rw [← Real.exp_log hε, ← Real.exp_add, Real.exp_le_exp]
  linarith

end Q484.Scales
