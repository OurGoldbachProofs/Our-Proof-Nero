import LebBase
open Real MeasureTheory Set
open scoped Real
noncomputable section
namespace Leb

theorem mom_den (r : ℝ) (hr : 0 < r) (hs : r < 1) (t : ℝ) :
    0 < 1-2*r*Real.cos t+r^2 := by
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr (Real.cos_le_one t)),
    sq_pos_of_pos (sub_pos.mpr hs)]

theorem poisson_continuous (r : ℝ) (hr : 0 < r) (hs : r < 1) : Continuous (poisson r) := by
  unfold poisson
  exact continuous_const.div ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const) (fun t => (mom_den r hr hs t).ne')

theorem mom_bound {h t : ℝ} (hp : 0 < h) (hs : h ≤ 1) (ht : |t| ≤ π) :
    poisson (Real.exp (-h)) t * (h^2 + t^2) ≤ 24*h := by
  have h1 : 1/3 ≤ Real.exp (-h) := by
    rw [Real.exp_neg]
    exact (one_div_le_one_div_of_le (Real.exp_pos h)
      ((Real.exp_le_exp.mpr hs).trans Real.exp_one_lt_three.le)).trans_eq (one_div _)
  have h2 : h/2 ≤ 1 - Real.exp (-h) := by
    rw [Real.exp_neg]
    have q : (Real.exp h)⁻¹ ≤ 1 - h/2 := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos h)]
      nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp h)
        (show 0 ≤ 1 - h/2 by linarith)]
    linarith
  have sn : |t| / 4 ≤ Real.sin (|t| / 2) := by
    have z := Real.mul_le_sin (x := |t| / 2) (by positivity) (by linarith)
    apply le_trans _ z
    rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_lt_four.le (abs_nonneg t)]
  have eq : Real.cos t = 1 - 2 * Real.sin (|t| / 2)^2 := by
    have a := Real.cos_two_mul' (|t| / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.cos_abs] at a
    linarith [Real.sin_sq_add_cos_sq (|t| / 2)]
  have h3 : t^2 / 16 ≤ Real.sin (|t| / 2)^2 := by
    have z := pow_le_pow_left₀ (by positivity) sn 2
    rw [div_pow,sq_abs] at z
    norm_num at z
    exact z
  have low : h^2 + t^2 ≤ 12 * (1-2*Real.exp (-h)*Real.cos t+Real.exp (-h)^2) := by
    rw [eq]
    nlinarith [pow_le_pow_left₀ (by positivity) h2 2,
      mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.sin (|t| / 2)))]
  have up : 1-Real.exp (-h)^2 ≤ 2*h := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.add_one_le_exp (-(2 * h))]
  have p := Real.exp_pos (-h)
  have s := Real.exp_lt_one_iff.mpr (show -h < 0 by linarith)
  unfold poisson
  rw [div_mul_eq_mul_div,div_le_iff₀ (mom_den _ p s t)]
  nlinarith [mul_le_mul_of_nonneg_right up (show 0 ≤ h^2 + t^2 by positivity),
    mul_le_mul_of_nonneg_left low hp.le]

theorem poisson_second_moment (h : ℝ) (hp : 0 < h) (hs : h ≤ 1) :
    (∫ t in -π..π, poisson (Real.exp (-h)) t * t^2) ≤ 200*h := by
  have p := Real.exp_pos (-h)
  have s := Real.exp_lt_one_iff.mpr (show -h < 0 by linarith)
  have c := poisson_continuous _ p s
  calc
    _ ≤ ∫ _t in -π..π, 24*h := by
      apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        ((c.mul (continuous_id.pow 2)).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro t ht
      have nn : 0 ≤ poisson (Real.exp (-h)) t := div_nonneg
        (by nlinarith) (mom_den _ p s t).le
      change poisson (Real.exp (-h)) t * t^2 ≤ 24*h
      exact le_trans (mul_le_mul_of_nonneg_left (show t^2 ≤ h^2+t^2 by nlinarith) nn)
        (mom_bound hp hs (abs_le.mpr ht))
    _ ≤ _ := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hp.le]

theorem poisson_first_moment (h : ℝ) (hp : 0 < h) (hs : h ≤ 1) :
    (∫ t in -π..π, poisson (Real.exp (-h)) t * |t|) ≤ 200*h*Real.log (4/h) := by
  have p := Real.exp_pos (-h)
  have s := Real.exp_lt_one_iff.mpr (show -h < 0 by linarith)
  have c := poisson_continuous _ p s
  have cmp : (∫ t in -π..π, poisson (Real.exp (-h)) t * |t|) ≤
      ∫ t in -π..π, 48*h * (h+|t|)⁻¹ := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((c.mul continuous_id.abs).intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ => 48*h * (h+|t|)⁻¹) from
        continuous_const.mul ((continuous_const.add continuous_id.abs).inv₀
          (fun t => ne_of_gt (by change 0 < h+|t|; positivity)))).intervalIntegrable _ _)
    intro t ht
    have nn : 0 ≤ poisson (Real.exp (-h)) t := div_nonneg
      (by nlinarith) (mom_den _ p s t).le
    change poisson (Real.exp (-h)) t * |t| ≤ 48*h * (h+|t|)⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < h+|t|),mul_assoc]
    have small : |t| * (h+|t|) ≤ 2*(h^2+t^2) := by
      nlinarith [sq_nonneg (h-|t|),sq_abs t]
    nlinarith [mul_le_mul_of_nonneg_left small nn,mom_bound hp hs (abs_le.mpr ht)]
  have cont : Continuous (fun t : ℝ => (h+|t|)⁻¹) :=
    (continuous_const.add continuous_id.abs).inv₀
      (fun t => ne_of_gt (by change 0 < h+|t|; positivity))
  have right : (∫ t in (0:ℝ)..π, (h+|t|)⁻¹) = Real.log ((h+π)/h) := by
    calc
      _ = ∫ t in (0:ℝ)..π, (h+t)⁻¹ := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le Real.pi_pos.le]
        exact fun t ht => by simp only [abs_of_nonneg ht.1]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => t⁻¹),
          add_zero,integral_inv_of_pos hp (by positivity)]
  have left : (∫ t in -π..0, (h+|t|)⁻¹) = Real.log ((h+π)/h) := by
    simpa only [abs_neg, neg_zero, right] using
      (intervalIntegral.integral_comp_neg (fun t : ℝ => (h+|t|)⁻¹) (a := 0) (b := π)).symm
  have le : Real.log ((h+π)/h) ≤ 2*Real.log (4/h) := by
    have u : (h+π)/h ≤ (4/h)^2 := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left Real.pi_lt_four.le hp.le]
    have b := Real.log_le_log (by positivity) u
    rw [Real.log_pow] at b
    norm_num at b
    exact b
  have nn := Real.log_nonneg (show 1 ≤ 4/h by rw [le_div_iff₀ hp]; linarith)
  apply cmp.trans
  rw [intervalIntegral.integral_const_mul,
     ← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (-π) 0)
       (cont.intervalIntegrable 0 π),left,right]
  nlinarith [mul_le_mul_of_nonneg_left le hp.le,mul_nonneg hp.le nn]
#print axioms poisson_first_moment
#print axioms poisson_second_moment
end Leb

