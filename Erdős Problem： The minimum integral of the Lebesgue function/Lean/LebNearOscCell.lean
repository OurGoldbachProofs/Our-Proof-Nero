import LebNearOscWeight

open Real MeasureTheory Filter
open scoped Real Interval
noncomputable section
namespace Leb.Osc
variable {d L : ℝ} {f : ℝ → ℝ} {n : ℕ}

theorem cell_error (hd : 0 < d) (hL : 0 ≤ L) (zero : f 0 = 0)
    (lip : ∀ s t, |f s - f t| ≤ L * |s-t|) (n : ℕ)
    {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hr : r ≤ π)
    {k : ℕ} (hk : (n : ℝ) * (l+r) = ↑(2*k+1) * π) :
    |∫ t in l..r, signal d n f t| ≤
    (wt d l * (L * (r-l)) + (wt d l - wt d r) * (L*l)) * (r-l) := by
  have hs : IntervalIntegrable (signal d n f) volume l r := by
    apply (signal_int hd hL zero lip n).mono_set
    rw [Set.uIcc_of_le hlr, Set.uIcc_of_le (by linarith [pi_pos] : -π ≤ π)]
    exact Set.Icc_subset_Icc (by linarith [pi_pos]) hr
  have eq : (∫ t in l..r, signal d n f t - wt d l * f l * wave n t) =
      ∫ t in l..r, signal d n f t := by
    rw [intervalIntegral.integral_sub hs ((wave_int n l r).const_mul _),
      intervalIntegral.integral_const_mul, wave_zero hk, mul_zero, sub_zero]
  rw [← eq, ← Real.norm_eq_abs]
  conv_rhs => rhs; rw [← abs_of_nonneg (sub_nonneg.mpr hlr)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Set.uIoc_of_le hlr] at ht
  have hp := ht.2.trans hr
  have hlt := wt_decreasing hd hl ht.1.le hp
  have htr := wt_decreasing hd (hl.trans ht.1) ht.2 hr
  have ha : |f t - f l| ≤ L * (r-l) := by
    apply (lip _ _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hL
  have hb := amp_bound zero lip l
  rw [abs_of_pos hl] at hb
  have decomp : signal d n f t - wt d l * f l * wave n t =
      (wt d t * (f t - f l) - (wt d l - wt d t) * f l) * wave n t := by
    unfold signal
    ring
  rw [Real.norm_eq_abs, decomp, abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (wave_bound n t)).trans
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (wt_nonneg _ _),abs_of_nonneg (sub_nonneg.mpr hlt)]
  exact add_le_add (mul_le_mul hlt ha (abs_nonneg _) (wt_nonneg _ _))
    (mul_le_mul (sub_le_sub_left htr _) hb (abs_nonneg _)
      (sub_nonneg.mpr (htr.trans hlt)))

theorem log_diff {k : ℝ} (hk : 1 ≤ k) :
    1 / k ≤ 2 * (log (k+1) - log k) := by
  have hk0 : 0 < k := by linarith
  have h := Real.log_le_sub_one_of_pos (x:=k / (k+1)) (by positivity)
  rw [Real.log_div hk0.ne' (by positivity)] at h
  have he : 1 / k ≤ 2 * (1 - k / (k+1)) := by
    field_simp
    linarith
  linarith

end Leb.Osc

