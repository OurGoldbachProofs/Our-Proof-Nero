import Mathlib
open Real MeasureTheory
open scoped Real
namespace Leb

private theorem abs_shifted_cos {n θ : ℝ} (hz : cos (n*θ) = 0) (t : ℝ) :
    |cos (n*t)| = |sin (n*t-n*θ)| := by
  have h : |sin (n*θ)| = 1 := by
    have s := sin_sq_add_cos_sq (n*θ)
    rw [hz,zero_pow (by decide : 2 ≠ 0),add_zero] at s
    nlinarith [sq_abs (sin (n*θ)),abs_nonneg (sin (n*θ))]
  rw [sin_sub,hz,mul_zero,zero_sub,abs_neg,abs_mul,h,mul_one]

private theorem singular_int {n θ : ℝ} (hn : 0 < n) (hz : cos (n*θ) = 0) (a b : ℝ) :
    IntervalIntegrable (fun t => |cos (n*t)| * (1 / |t-θ|)) volume a b := by
  apply (intervalIntegrable_const (c := n)).mono_fun
  · exact (by fun_prop : Measurable (fun t : ℝ => |cos (n*t)| * (1 / |t-θ|))).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn,
      abs_of_nonneg (show 0 ≤ |cos (n*t)| * (1 / |t-θ|) by positivity),
      ← mul_div_assoc,mul_one,abs_shifted_cos hz]
    by_cases he : t = θ
    · simp [he, hn.le]
    rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he)),← mul_sub]
    simpa [abs_mul,abs_of_pos hn] using (Real.abs_sin_le_abs (x := n*(t-θ)))

theorem cheb_translate {n θ : ℝ} (hn : 0 < n) (ht : θ ∈ Set.Ioo 0 π) (hz : cos (n*θ) = 0)
    (hi : IntervalIntegrable (fun t => |cos (n*t)| * (sin t / |cos t-cos θ| - 1 / |t-θ|)) volume 0 π) :
    (∫ t in (0 : ℝ)..π, |cos (n*t)| * (sin t / |cos t-cos θ|)) =
      (∫ t in (0 : ℝ)..π, |cos (n*t)| * (sin t / |cos t-cos θ| - 1 / |t-θ|)) +
      (∫ u in (0 : ℝ)..n*θ, |sin u| / u) +
      (∫ u in (0 : ℝ)..n*(π-θ), |sin u| / u) := by
  have left : (∫ t in (0 : ℝ)..θ, |cos (n*t)| * (1 / |t-θ|)) =
      (∫ u in (0 : ℝ)..n*θ, |sin u| / u) := by
    have h := intervalIntegral.smul_integral_comp_sub_mul (a := 0) (b := θ)
      (fun u : ℝ => |sin u| / u) n (n*θ)
    rw [sub_self,mul_zero,sub_zero,smul_eq_mul,← intervalIntegral.integral_const_mul] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t ht'
    rw [Set.uIcc_of_le ht.1.le] at ht'
    dsimp only
    rw [abs_shifted_cos hz,← abs_neg (sin _),← sin_neg, neg_sub,
      abs_of_nonpos (sub_nonpos.mpr ht'.2), neg_sub,← mul_sub]
    by_cases he : θ = t
    · simp [he]
    field_simp [sub_ne_zero.mpr he]
  have right : (∫ t in θ..π, |cos (n*t)| * (1 / |t-θ|)) =
      (∫ u in (0 : ℝ)..n*(π-θ), |sin u| / u) := by
    have h := intervalIntegral.smul_integral_comp_mul_sub (a := θ) (b := π)
      (fun u : ℝ => |sin u| / u) n (n*θ)
    rw [sub_self,← mul_sub,smul_eq_mul,← intervalIntegral.integral_const_mul] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t ht'
    rw [Set.uIcc_of_le ht.2.le] at ht'
    dsimp only
    rw [abs_shifted_cos hz,abs_of_nonneg (sub_nonneg.mpr ht'.1),← mul_sub]
    by_cases he : t = θ
    · simp [he]
    field_simp [sub_ne_zero.mpr he]
  rw [add_assoc,← left,← right,intervalIntegral.integral_add_adjacent_intervals
      (singular_int hn hz 0 θ) (singular_int hn hz θ π),
      ← intervalIntegral.integral_add hi (singular_int hn hz 0 π)]
  apply intervalIntegral.integral_congr
  intro t _
  ring
#print axioms cheb_translate
end Leb
