import Mathlib
open Real MeasureTheory
open scoped Real
namespace Leb

theorem cos_abs_centered_zero :
    (∫ x in (0:ℝ)..π, |cos x| - 2/π) = 0 := by
  have h : Continuous (fun x : ℝ => |cos x|) := continuous_cos.abs
  have left : (∫ x in (0:ℝ)..π/2, |cos x|) = ∫ x in (0:ℝ)..π/2, cos x := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by positivity : (0:ℝ) ≤ π/2)] at ht
    exact abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1,pi_pos]) ht.2)
  have right : (∫ x in π/2..π, |cos x|) = ∫ x in π/2..π, -cos x := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith [pi_pos] : π/2 ≤ π)] at ht
    exact abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2,pi_pos]))
  rw [intervalIntegral.integral_sub (h.intervalIntegrable _ _) intervalIntegrable_const,
    ← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 (π/2))
      (h.intervalIntegrable (π/2) π), left, right, intervalIntegral.integral_neg,
    integral_cos, integral_cos, intervalIntegral.integral_const]
  simp only [sin_pi_div_two, sin_zero, sin_pi, smul_eq_mul]
  field_simp
  <;> ring

theorem centered_cos_primitive_bound (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    |∫ t in (0:ℝ)..x, |cos (n*t)| - 2/π| ≤ (2*π)/n := by
  let f : ℝ → ℝ := fun t => |cos t| - 2/π
  have hf : Continuous f := continuous_cos.abs.sub continuous_const
  have per : Function.Periodic (fun y => ∫ t in (0:ℝ)..y, f t) π := by
    intro y
    change (∫ t in (0:ℝ)..y+π, f t) = ∫ t in (0:ℝ)..y, f t
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 π)
      (hf.intervalIntegrable π (y+π)), show (∫ t in (0:ℝ)..π, f t) = 0 from cos_abs_centered_zero,
      zero_add]
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := y) f π
    simpa [f, cos_add_pi] using h.symm
  have bound (y : ℝ) : |∫ t in (0:ℝ)..y, f t| ≤ 2*π := by
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico pi_pos y 0
    rw [zero_add] at hk
    have hb : ∀ t : ℝ, ‖f t‖ ≤ 2 := by
      intro t
      rw [Real.norm_eq_abs]
      unfold f
      have ha : (2:ℝ)/π ≤ 1 := (div_le_iff₀ pi_pos).2 (by linarith [pi_gt_three])
      exact abs_le.mpr ⟨by linarith [abs_nonneg (cos t)], by linarith [abs_cos_le_one t,show (0:ℝ) ≤ 2/π by positivity]⟩
    have eq : (∫ t in (0:ℝ)..y-k • π, f t) = ∫ t in (0:ℝ)..y, f t := per.sub_zsmul_eq k
    rw [← eq, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hb t)).trans ?_
    rw [sub_zero, abs_of_nonneg hk.1]
    exact mul_le_mul_of_nonneg_left hk.2.le (by norm_num)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change |∫ t in (0:ℝ)..x, f (n*t)| ≤ _
  rw [intervalIntegral.integral_comp_mul_left f hn'.ne', mul_zero, smul_eq_mul, abs_mul,
    abs_inv, abs_of_pos hn', div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (bound _) (by positivity)

#print axioms centered_cos_primitive_bound
end Leb
