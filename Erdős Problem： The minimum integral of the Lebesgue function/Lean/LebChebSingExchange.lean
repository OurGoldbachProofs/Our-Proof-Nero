import LebBase
open Real MeasureTheory Filter
open scoped Real Topology
noncomputable section
namespace Leb
theorem singular_exchange (T : ℝ) (ht : 1 ≤ T)
    (four : ∀ y : ℝ, HasSum (fun k : ℕ => (1-Real.cos (2*((k:ℝ)+1)*y)) / ((2*((k:ℝ)+1))^2-1)) (π/4*|Real.sin y|)) :
    HasSum (fun k : ℕ => (∫ u in (0 : ℝ)..2*((k:ℝ)+1)*T, (1-Real.cos u)/u) / ((2*((k:ℝ)+1))^2-1)) (π/4*(∫ u in 0..T, |Real.sin u|/u)) := by
  have pt : 0 < T := by linarith
  let f (k : ℕ) (u : ℝ) := (1-Real.cos (2*((k:ℝ)+1)*u)) / ((2*((k:ℝ)+1))^2-1) / u
  let μ := volume.restrict (Set.Ioc (0:ℝ) T)
  have fl : ∀ u, HasSum (fun k => f k u) (π/4*(|Real.sin u|/u)) := by
    intro u
    rw [← mul_div_assoc]
    exact (four u).div_const u
  have hu : ∀ᵐ u ∂μ, 0 < u := (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => h.1)
  have ht' : Integrable (fun u => ∑' k, f k u) μ := by
    haveI : IsFiniteMeasure μ := by unfold μ; infer_instance
    simp_rw [fun u => (fl u).tsum_eq]
    apply (integrable_const (π/4 : ℝ)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards [hu] with u h
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one h).mpr
      (by simpa only [abs_of_pos h] using (Real.abs_sin_le_abs (x := u))))
  have hs := hasSum_integral_of_dominated_convergence (μ := μ) (F := f) f
    (fun k => by unfold f; apply Measurable.aestronglyMeasurable; fun_prop) (by
      intro k
      filter_upwards [hu] with u h
      rw [Real.norm_eq_abs]
      apply le_of_eq
      apply abs_of_nonneg
      have hd : 0 < (2*((k:ℝ)+1))^2-1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) hd.le) h.le)
    (Eventually.of_forall fun u => (fl u).summable) ht' (Eventually.of_forall fl)
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le pt.le]
  apply hs.congr_fun
  intro k
  symm
  change (∫ u in Set.Ioc 0 T, f k u) = _
  rw [← intervalIntegral.integral_of_le pt.le]
  let c := 2*((k:ℝ)+1)
  have hc : c ≠ 0 := by unfold c; positivity
  have eq : f k = fun u => c*((1-Real.cos (c*u))/(c*u)) / (c^2-1) := by
    ext u
    change (1-Real.cos (c*u))/(c^2-1)/u = _
    simp only [div_eq_mul_inv,mul_inv_rev]
    linear_combination - (1-Real.cos (c*u)) * (c^2-1)⁻¹ * u⁻¹ * (mul_inv_cancel₀ hc)
  rw [eq,intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u => (1-Real.cos u)/u) hc,
    mul_zero,smul_eq_mul,mul_inv_cancel_left₀ hc]
end Leb

