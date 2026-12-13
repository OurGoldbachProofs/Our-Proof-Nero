import LebBase
open Real MeasureTheory Filter
open scoped Real
noncomputable section
namespace Leb
private def major (n d x : ℝ) := 64/(1+n*x) + 256*d^3/(d+x)^2

private theorem point {n d x y z : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xy : x ≤ 4*y) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hz2 : z ≤ n*x) :
    g d y / y * ((2*π/n + 4*y^2)*z) ≤ major n d x := by
  have hg : 0 ≤ g d y := by unfold g; positivity
  have hg1 : g d y ≤ 1 := by
    unfold g
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (y*d),sq_nonneg (y^2)]
  rcases hy.eq_or_lt with rfl|pos
  · simp only [div_zero,zero_mul]
    unfold major
    positivity
  have first : g d y / y * (2*π/n*z) ≤ 64 / (1+n*x) := by
    have h : z * (1+n*x) ≤ 8*n*y := by
      nlinarith [mul_le_mul_of_nonneg_left xy hn.le,mul_le_mul_of_nonneg_right hz1 (show 0 ≤ n*x by positivity)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right
      (show g d y * π ≤ 4 by nlinarith [mul_le_mul_of_nonneg_right hg1 pi_pos.le,pi_lt_four])
      (show 0 ≤ z*(1+n*x) by positivity)]
  have second : g d y / y * (4*y^2*z) ≤ 256*d^3/(d+x)^2 := by
    have u : (d+x)^2 ≤ 32*(y^2+d^2) := by
      nlinarith [sq_nonneg (d-x),pow_le_pow_left₀ hx xy 2,sq_nonneg d]
    have v : d*y ≤ (y^2+4*d^2)/2 := by nlinarith [sq_nonneg (y-d),sq_nonneg d]
    calc
      _ ≤ g d y / y * (4*y^2*1) := by gcongr
      _ ≤ _ := by
        unfold g
        field_simp
        nlinarith [mul_le_mul v u (sq_nonneg _) (by positivity)]
  unfold major
  linarith

private theorem estimate {n d t : ℝ} (hn : 0 < n) (hd : 0 < d) (ht : |t| ≤ π) :
    g d (a t) / a t * ((2*π/n + 4*(a t)^2)*|sin (n*t)|) ≤ major n d |t| := by
  apply point hn hd (abs_nonneg _) (abs_nonneg _) _ (abs_nonneg _) (abs_sin_le_one _)
  · simpa [abs_mul,abs_of_pos hn] using (show |sin (n*t)| ≤ |n*t| from abs_sin_le_abs)
  · have hh : |t|/π ≤ a t := by
      have aux := Real.mul_le_sin (show 0 ≤ |t|/2 by positivity) (by linarith)
      rw [show 2 / π * (|t|/2) = |t|/π by ring] at aux
      unfold a w
      rcases le_total 0 t with h|h
      · rw [abs_of_nonneg h] at aux ⊢
        exact aux.trans (le_abs_self _)
      · rw [abs_of_nonpos h,neg_div 2 t,sin_neg] at aux
        rw [abs_of_nonpos h]
        exact aux.trans (neg_le_abs _)
    have h := (div_le_iff₀ pi_pos).mp hh
    exact h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right pi_lt_four.le (abs_nonneg _))

private theorem majorInt (n : ℕ) {d : ℝ} (hd : 0 < d) :
    IntervalIntegrable (fun t => major n d |t|) volume (-π) π := by
  apply Continuous.intervalIntegrable
  unfold major
  fun_prop (disch := intros; positivity)

theorem weight_error_integrable (n : ℕ) (d : ℝ) (hd : 0 < d) (hn : 0 < n) :
    IntervalIntegrable (fun t => g d (a t) / a t * ((2*π/n + 4*(a t)^2) * |Real.sin (n*t)|)) volume (-π) π := by
  apply (majorInt n hd).mono_fun'
  · unfold g a w
    fun_prop
  · rw [Set.uIoc_of_le (by linarith [pi_pos] : -π ≤ π)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold g a w; positivity)]
    exact estimate (by exact_mod_cast hn) hd (abs_le.mpr ⟨ht.1.le,ht.2⟩)
private theorem evalMajor {n d : ℝ} (hn : 0 < n) (hd : 0 < d) :
    (∫ t in (0:ℝ)..π, major n d t) ≤ 64/n * log (1+n*π) + 256*d^2 := by
  let f (t : ℝ) := 64/n * log (1+n*t) - 256*d^3/(d+t)
  have der : ∀ t ∈ Set.uIcc (0:ℝ) π, HasDerivAt f (major n d t) t := by
    rw [Set.uIcc_of_le pi_pos.le]
    intro t ht
    have ht0 := ht.1
    have l := ((hasDerivAt_id' t).const_mul n).const_add 1
    have m := (hasDerivAt_id' t).const_add d
    unfold f major
    convert ((l.log (by positivity)).const_mul (64/n)).sub
      ((hasDerivAt_const t (256*d^3)).div m (by positivity)) using 1
    field_simp
    ring
  have integ : IntervalIntegrable (major n d) volume 0 π := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le pi_pos.le]
    intro t ht
    have ht0 := ht.1
    apply ContinuousAt.continuousWithinAt
    unfold major
    fun_prop (disch := intros; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der integ]
  unfold f
  rw [mul_zero,add_zero,log_one,mul_zero,add_zero,show 256*d^3/d=256*d^2 by field_simp]
  linarith [show 0 ≤ 256*d^3/(d+π) by positivity]
theorem weight_error : ∀ᶠ M : ℝ in atTop, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    (∫ t in (-π)..π, g (delta M n) (a t) / a t * ((2*π/n + 4*(a t)^2) * |Real.sin (n*t)|)) ≤ C * rate n := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
  refine ⟨256+5120*M,?_⟩
  filter_upwards [eventually_ge_atTop (5:ℕ), (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)] with n hn hl
  change 1 ≤ log n at hl
  have H : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hp : 0 < log n := by linarith
  have hd : 0 < delta M n := by unfold delta h; positivity
  have hm := majorInt n hd
  have le : -π ≤ π := by linarith [pi_pos]
  apply le_trans (intervalIntegral.integral_mono_on le (weight_error_integrable n _ hd (by omega)) hm
    (fun t ht => estimate hn' hd (abs_le.mpr ht)))
  let f := fun t : ℝ => major n (delta M n) |t|
  have hi : IntervalIntegrable f volume 0 π := by
    unfold f
    apply Continuous.intervalIntegrable
    unfold major
    fun_prop (disch := intros; positivity)
  have hj : IntervalIntegrable f volume (-π) 0 := by
    unfold f
    apply Continuous.intervalIntegrable
    unfold major
    fun_prop (disch := intros; positivity)
  have eq : (∫ t in (-π)..0, f t) = ∫ t in (0:ℝ)..π, f t := by
    simpa [f] using (intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := π) f).symm
  have eq2 : (∫ t in (0:ℝ)..π, f t) = ∫ t in (0:ℝ)..π, major n (delta M n) t := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le pi_pos.le]
    exact fun t ht => by simp [f,abs_of_nonneg ht.1]
  change (∫ t in (-π)..π, f t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hj hi,eq,eq2]
  have L : log (1+n*π) ≤ 2*log n ^ 2 := by
    have b := Real.log_le_log (show (0:ℝ) < 1+n*π by positivity)
      (show 1+n*π ≤ (n:ℝ)^2 by nlinarith [pi_lt_four])
    rw [Real.log_pow] at b
    norm_num at b
    nlinarith
  have bound := (evalMajor hn' hd).trans (add_le_add_left (mul_le_mul_of_nonneg_left L (show 0 ≤ 64/(n:ℝ) by positivity)) _)
  apply le_trans (add_le_add bound bound)
  unfold delta rate h
  rw [Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)
#print axioms weight_error
end Leb
