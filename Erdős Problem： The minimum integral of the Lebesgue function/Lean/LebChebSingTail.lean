import Mathlib
open Real MeasureTheory Filter Set
open scoped Real Topology
noncomputable section
namespace Leb

theorem cosine_continuous : Continuous (fun u : ℝ => (1 - Real.cos u) / u) := by
  have eq : (fun u : ℝ => (1 - Real.cos u) / u) =
      fun u => Real.sin (u / 2) * Real.sinc (u / 2) := by
    funext u
    by_cases h : u = 0
    · simp [h]
    rw [Real.sinc_of_ne_zero (div_ne_zero h two_ne_zero)]
    have e : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
      have r := Real.cos_two_mul (u / 2)
      rw [show 2 * (u / 2) = u by ring] at r
      nlinarith [Real.sin_sq_add_cos_sq (u / 2)]
    rw [e]
    field_simp
  rw [eq]
  exact (Real.continuous_sin.comp (continuous_id.div_const 2)).mul
    (Real.continuous_sinc.comp (continuous_id.div_const 2))

theorem cosine_integrable (a b : ℝ) :
    IntervalIntegrable (fun u => (1 - Real.cos u) / u) volume a b :=
  cosine_continuous.intervalIntegrable a b

private def corrected (c x : ℝ) :=
  (∫ u in (0 : ℝ)..x, (1 - Real.cos u) / u) - Real.log x + (Real.sin x + c) / x

private theorem corrected_deriv (c x : ℝ) (hx : 0 < x) :
    HasDerivAt (corrected c) (-(Real.sin x + c) / x ^ 2) x := by
  have h := intervalIntegral.integral_hasDerivAt_right (cosine_integrable 0 x)
    (cosine_continuous.stronglyMeasurableAtFilter _ _) cosine_continuous.continuousAt
  unfold corrected
  convert (h.sub (Real.hasDerivAt_log hx.ne')).add
    (((Real.hasDerivAt_sin x).add_const c).div (hasDerivAt_id' x) hx.ne') using 1
  all_goals first | rfl | (field_simp; ring)

theorem cosine_tail (limit : Tendsto (fun n : ℕ =>
    (∫ u in (0 : ℝ)..2 * Real.pi * n, (1 - Real.cos u) / u) - Real.log (2 * Real.pi * n))
    atTop (𝓝 Real.eulerMascheroniConstant)) (v : ℝ) (hv : 1 ≤ v) :
    |(∫ u in (0 : ℝ)..v, (1 - Real.cos u) / u) - Real.log v - Real.eulerMascheroniConstant| ≤ 3 / v := by
  have pos : 0 < v := by linarith
  have ht : Tendsto (fun n : ℕ => 2 * Real.pi * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have lim (c : ℝ) : Tendsto (fun n : ℕ => corrected c (2 * Real.pi * n)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    have h : Tendsto (fun n : ℕ => c / (2 * Real.pi * n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    have eq (n : ℕ) : Real.sin (2 * Real.pi * n) = 0 := by
      rw [show 2 * Real.pi * n = 2 * ((n : ℝ) * Real.pi) by ring, Real.sin_two_mul, Real.sin_nat_mul_pi]
      ring
    simpa only [corrected, eq, zero_add, add_zero] using limit.add h
  have cont (c : ℝ) : ContinuousOn (corrected c) (Ioi 0) :=
    fun x hx => (corrected_deriv c x hx).continuousAt.continuousWithinAt
  have up : MonotoneOn (corrected (-1)) (Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _) (cont _)
      (fun x hx => (corrected_deriv _ x (interior_subset hx)).hasDerivWithinAt)
      (fun x _ => div_nonneg (by linarith [Real.sin_le_one x]) (sq_nonneg _))
  have down : AntitoneOn (corrected 1) (Ioi 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (cont _)
      (fun x hx => (corrected_deriv _ x (interior_subset hx)).hasDerivWithinAt)
      (fun x _ => div_nonpos_of_nonpos_of_nonneg (by linarith [Real.neg_one_le_sin x]) (sq_nonneg _))
  have h1 : corrected (-1) v ≤ Real.eulerMascheroniConstant := by
    apply ge_of_tendsto (lim (-1))
    filter_upwards [ht.eventually (eventually_ge_atTop v)] with n hn
    exact up pos (lt_of_lt_of_le pos hn) hn
  have h2 : Real.eulerMascheroniConstant ≤ corrected 1 v := by
    apply le_of_tendsto (lim 1)
    filter_upwards [ht.eventually (eventually_ge_atTop v)] with n hn
    exact down pos (lt_of_lt_of_le pos hn) hn
  unfold corrected at h1 h2
  rw [abs_le]
  constructor
  · linarith [div_le_div_of_nonneg_right (show Real.sin v + 1 ≤ 3 by linarith [Real.sin_le_one v]) pos.le]
  · have h := div_le_div_of_nonneg_right (show (-3 : ℝ) ≤ Real.sin v + -1 by linarith [Real.neg_one_le_sin v]) pos.le
    rw [neg_div] at h
    linarith

#print axioms cosine_tail
end Leb
