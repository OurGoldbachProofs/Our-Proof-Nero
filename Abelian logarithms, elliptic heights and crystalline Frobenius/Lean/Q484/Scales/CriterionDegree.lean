import Q484.Scales.CriterionBudget
import Q484.Scales.Precision

namespace Q484.Scales
open Filter Asymptotics

theorem criterion_degree {m D : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hd : Tendsto D atTop atTop)
    (hl : (fun i => Real.log (D i : ℝ)) =o[atTop] (fun i => Real.log (m i : ℝ)))
    (hr : (fun i => Real.log (smoothR (m i))) =o[atTop] (fun i => Real.log (D i : ℝ)))
    (a c : ℝ) :
    ∀ᶠ i in atTop, ∀ n : ℕ, (n : ℝ) ≤ precision a (m i) (D i) * smoothR (m i)^c →
      n + 1 ≤ m i ^ 3 ∧ n + 1 ≤ m i ^ D i := by
  filter_upwards [hm.eventually (eventually_ge_atTop 2),
    hd.eventually (eventually_ge_atTop 3),
    (precision_limit hm hd hl hr a c).eventually
      (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with i hi hj h
  have hm1 : (1 : ℝ) < m i := by exact_mod_cast (show 1 < m i by omega)
  have hm0 := zero_lt_one.trans hm1
  have hd0 : (0 : ℝ) < D i := by exact_mod_cast (show 0 < D i by omega)
  have hp : 0 < precision a (m i) (D i) * smoothR (m i)^c := by
    have := smoothR_pos (m i)
    unfold precision
    positivity
  have hlog : Real.log (precision a (m i) (D i) * smoothR (m i)^c) ≤
      Real.log ((m i : ℝ)^2) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    exact ((div_lt_iff₀ (Real.log_pos hm1)).mp h).le
  have hb := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hp, Real.exp_log (by positivity)] at hb
  intro n hn
  have hn' : n ≤ m i ^ 2 := by exact_mod_cast hn.trans hb
  have h3 := grid_degree_succ hi hn'
  exact ⟨h3, h3.trans (Nat.pow_le_pow_right (by omega) hj)⟩

theorem criterion_radix {k : ℕ} (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, 0 < d → m^4 ≤ 2^(auxU k m) * d := by
  filter_upwards [grid_size hk 4] with m h
  intro d hd
  exact h.trans (by simpa using Nat.mul_le_mul_left (2^(auxU k m)) hd)

end Q484.Scales
