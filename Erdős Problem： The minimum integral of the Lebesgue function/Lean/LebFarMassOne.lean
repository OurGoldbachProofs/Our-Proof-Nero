import LebBase
open Real MeasureTheory Filter intervalIntegral
open scoped Real
noncomputable section
namespace Leb
-- Plan 06:56-07:04 UTC. Replace the two-dimensional torus change of
-- variables by a positive separable majorant and reuse the shift integral.
def invA (d t : ℝ) := 1 / (a t + d)

theorem contInvA {d : ℝ} (hd : 0 < d) : Continuous (invA d) := by
  unfold invA a w
  apply Continuous.div (f := fun _ : ℝ => (1:ℝ)) (g := fun t => |Real.sin (t/2)| + d) continuous_const (by fun_prop)
  intro t; positivity

theorem invA_period (d : ℝ) : Function.Periodic (invA d) (2 * π) := by
  intro x
  simp only [invA,a,w,show (x + 2 * π) / 2 = x/2 + π by ring, sin_add_pi, abs_neg]

theorem invA_translate (d s : ℝ) :
    (∫ t in (-π)..π, invA d (t+s)) = ∫ t in (-π)..π, invA d t := by
  rw [integral_comp_add_right]
  convert (invA_period d).intervalIntegral_add_eq (-π+s) (-π) using 2 <;> ring

set_option maxHeartbeats 1200000 in
theorem invA_log (n : ℕ) (hn : 5 ≤ n) (d : ℝ) (hd : 1/(n:ℝ) ≤ d) :
    (∫ t in (-π)..π, invA d t) ≤ 4 * π * Real.log n := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have dp : 0 < d := lt_of_lt_of_le (by positivity) hd
  have pp := Real.pi_pos
  have ci := contInvA dp
  have neg : (∫ t in (-π)..0, invA d t) = ∫ t in (0:ℝ)..π, invA d t := by
    have e := integral_comp_sub_left (a := (0:ℝ)) (b := π) (invA d) 0
    simpa only [zero_sub,neg_zero,invA,a,w,neg_div,sin_neg,abs_neg] using e.symm
  have sub : (∫ t in (0:ℝ)..π, invA d t) ≤
      ∫ t in (0:ℝ)..π, π * (1/(t+d)) := by
    apply integral_mono_on pp.le (ci.intervalIntegrable _ _)
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le pp.le]
      have hdiv : ContinuousOn (fun t : ℝ => 1/(t+d)) (Set.Icc 0 π) := by
        apply ContinuousOn.div (f := fun _ : ℝ => (1:ℝ)) (g := fun t => t+d) continuousOn_const (by fun_prop)
        intro t ht
        exact ne_of_gt (add_pos_of_nonneg_of_pos ht.1 dp)
      exact continuousOn_const.mul hdiv
    intro t ht
    have h := Real.mul_le_sin (x := t/2) (by linarith [ht.1]) (by linarith [ht.2])
    rw [show 2 / π * (t/2) = t / π by ring] at h
    have l := (div_le_iff₀ pp).mp (h.trans (le_abs_self _))
    have tp := add_pos_of_nonneg_of_pos ht.1 dp
    unfold invA a w
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) tp]
    nlinarith [Real.pi_gt_three]
  rw [intervalIntegral.integral_const_mul,integral_comp_add_right (fun x : ℝ => 1/x),zero_add,
    integral_one_div_of_pos dp (by positivity)] at sub
  have bd : (π+d)/d ≤ (n:ℝ)*n := by
    have he := (div_le_iff₀ np).mp hd
    apply (div_le_iff₀ dp).mpr
    nlinarith [Real.pi_lt_four,mul_le_mul_of_nonneg_right he np.le,mul_le_mul_of_nonneg_left hn' dp.le]
  have logbd := Real.log_le_log (by positivity) bd
  rw [Real.log_mul np.ne' np.ne'] at logbd
  rw [← integral_add_adjacent_intervals (ci.intervalIntegrable (-π) 0)
    (ci.intervalIntegrable 0 π),neg]
  nlinarith [mul_le_mul_of_nonneg_left logbd pp.le]

theorem a_shift_log (n : ℕ) (hn : 5 ≤ n) (d : ℝ) (hd : 1/(n:ℝ) ≤ d) (s : ℝ) :
    (∫ t in (-π)..π, 1 / (a (t - s) + d)) ≤ 4 * π * Real.log n ∧
    (∫ t in (-π)..π, 1 / (a (t + s) + d)) ≤ 4 * π * Real.log n := by
  simp only [sub_eq_add_neg]
  exact ⟨(invA_translate d (-s)).trans_le (invA_log n hn d hd),
    (invA_translate d s).trans_le (invA_log n hn d hd)⟩
#print axioms a_shift_log
end Leb
