import LebExamplesBasis
open Real
open scoped Real BigOperators
noncomputable section
namespace Leb.Examples

open intervalIntegral

private theorem split_even {f : ℝ → ℝ} (hc : Continuous f)
    (he : ∀ t, f (-t) = f t) (b : ℝ) :
    (∫ t in (-1 : ℝ)..1, f t) =
      2 * ((∫ t in (0 : ℝ)..b, f t) + (∫ t in b..1, f t)) := by
  have h := integral_comp_neg (a := (0:ℝ)) (b := (1:ℝ)) f
  simp only [he, neg_zero] at h
  rw [integral_add_adjacent_intervals (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b 1),
    ← integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1),
    ← h, two_mul]

theorem two_integral {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    integral (two b) = b + 1/b := by
  have hin : (∫ t in (0:ℝ)..b, lebesgue (two b) t) = ∫ _ in (0:ℝ)..b, (1:ℝ) := by
    apply integral_congr
    intro t ht
    rw [Set.uIcc_of_le hb.le] at ht
    rw [two_formula hb, abs_of_nonneg ht.1, max_eq_left]
    exact (div_le_iff₀ hb).mpr (by simpa using ht.2)
  have hout : (∫ t in b..1, lebesgue (two b) t) = ∫ t in b..1, t/b := by
    apply integral_congr
    intro t ht
    rw [Set.uIcc_of_le hb'] at ht
    rw [two_formula hb, abs_of_nonneg (hb.le.trans ht.1), max_eq_right]
    exact (le_div_iff₀ hb).mpr (by simpa using ht.1)
  rw [integral, split_even (continuous_fn _) (fun t => by simp [two_formula hb]) b, hin, hout,
    integral_const, smul_eq_mul, integral_div, integral_id]
  field_simp <;> ring

theorem three_inside {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : |t| ≤ b) :
    lebesgue (three b) t = 1 + |t|/b - t^2/b^2 := by
  have h : t^2 ≤ b^2 := by simpa using pow_le_pow_left₀ (abs_nonneg t) ht 2
  rw [three_formula hb, max_eq_left ((div_le_iff₀ hb).mpr (by simpa using ht)),
    abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < b^2)).mpr
      (by simpa using h)))]
  ring

theorem three_outside {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : b ≤ |t|) :
    lebesgue (three b) t = 2*t^2/b^2 - 1 := by
  have h : b^2 ≤ t^2 := by simpa using pow_le_pow_left₀ hb.le ht 2
  rw [three_formula hb, max_eq_right ((le_div_iff₀ hb).mpr (by simpa using ht)),
    abs_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ (by positivity : 0 < b^2)).mpr
      (by simpa using h))), ← sq, div_pow, sq_abs]
  ring

theorem three_integral {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    integral (three b) = 3*b + 4/(3*b^2) - 2 := by
  have hin : (∫ t in (0:ℝ)..b, lebesgue (three b) t) =
      ∫ t in (0:ℝ)..b, 1 + t/b - t^2/b^2 := by
    apply integral_congr
    intro t ht
    rw [Set.uIcc_of_le hb.le] at ht
    rw [three_inside hb (show |t| ≤ b by rw [abs_of_nonneg ht.1]; exact ht.2),
      abs_of_nonneg ht.1]
  have hout : (∫ t in b..1, lebesgue (three b) t) = ∫ t in b..1, 2*t^2/b^2 - 1 := by
    apply integral_congr
    intro t ht
    rw [Set.uIcc_of_le hb'] at ht
    exact three_outside hb (ht.1.trans (le_abs_self t))
  rw [integral, split_even (continuous_fn _) (fun t => by simp [three_formula hb]) b, hin, hout,
    integral_sub,integral_add,integral_sub,integral_const,integral_const,
    smul_eq_mul,smul_eq_mul,integral_div,integral_div,integral_div,integral_const_mul,
    integral_pow,integral_pow,integral_id]
  · norm_num
    field_simp <;> ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

#print axioms two_integral
#print axioms three_integral
end Leb.Examples
