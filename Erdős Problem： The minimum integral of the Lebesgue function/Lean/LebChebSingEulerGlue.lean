import Mathlib
open Real MeasureTheory Filter Topology
open scoped Real
namespace Leb

theorem euler_glue (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 π))
    (df : ∀ t, f t = 1/t - Real.cos (t/2) / Real.sin (t/2) / 2)
    (hfi : (∫ t in (0:ℝ)..π, f t) = Real.log (π / 2))
    (rl : Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..π, f t * Real.cos ((2*n:ℝ)*t)) atTop (𝓝 0))
    (hk : ∀ n : ℕ, IntervalIntegrable (fun t => (1-Real.cos ((2*n : ℝ)*t)) * (Real.cos (t/2) / Real.sin (t/2) / 2)) volume 0 π)
    (hj : ∀ n : ℕ, (∫ t in (0 : ℝ)..π, (1-Real.cos ((2*n : ℝ)*t)) * (Real.cos (t/2) / Real.sin (t/2) / 2)) = 2 * (harmonic (2*n) : ℝ) - harmonic n) :
    Tendsto (fun n : ℕ => (∫ u in (0 : ℝ)..2 * π * n, (1 - Real.cos u) / u) - Real.log (2 * π * n)) atTop (𝓝 Real.eulerMascheroniConstant) := by
  have td : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
  have tl := (((Real.tendsto_harmonic_sub_log.comp td).const_mul (2:ℝ)).sub
    Real.tendsto_harmonic_sub_log).sub rl
  rw [show 2 * Real.eulerMascheroniConstant - Real.eulerMascheroniConstant - 0 =
    Real.eulerMascheroniConstant by ring] at tl
  apply tl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have fi := hf.intervalIntegrable_of_Icc Real.pi_pos.le (μ := volume)
  have ci : IntervalIntegrable (fun t => f t * Real.cos ((2*n:ℝ)*t)) volume 0 π :=
    (hf.mul (by fun_prop)).intervalIntegrable_of_Icc Real.pi_pos.le
  have aux : (∫ u in (0 : ℝ)..2 * π * n, (1 - Real.cos u) / u) =
      2 * (harmonic (2*n) : ℝ) - harmonic n + (Real.log (π/2) -
      (∫ t in (0:ℝ)..π, f t * Real.cos ((2*n:ℝ)*t))) := by
    rw [← hj, ← hfi, ← intervalIntegral.integral_sub fi ci,
      ← intervalIntegral.integral_add (hk n) (fi.sub ci)]
    have e := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := π)
      (fun u : ℝ => (1 - Real.cos u) / u) (2 * (n:ℝ))
    rw [mul_zero, show 2*(n:ℝ)*π = 2*π*n by ring, smul_eq_mul,
      ← intervalIntegral.integral_const_mul] at e
    rw [← e]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [Pi.add_apply,Pi.sub_apply,df]
    by_cases ht : t = 0
    · simp [ht]
    field_simp
    <;> ring
  simp only [Function.comp_apply,aux,Nat.cast_mul,Nat.cast_ofNat,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hn',
    Real.log_mul (by positivity : (2:ℝ)*π ≠ 0) hn',
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) Real.pi_ne_zero,
    Real.log_div Real.pi_ne_zero (by norm_num : (2:ℝ) ≠ 0)]
  ring
#print axioms euler_glue
end Leb
