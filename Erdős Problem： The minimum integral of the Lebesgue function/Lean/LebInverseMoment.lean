import LebInverseMomentBase
import LebRecipMom
import LebInverseTranslateK
open Real MeasureTheory Filter
open scoped Real Topology
namespace Leb
set_option maxHeartbeats 1000000
theorem inv_K_cont {d : ℝ} (hd : 0 < d) (t : ℝ) : Continuous (K d t) := by
  have v : ∀ e : ℝ, 0 < e → Continuous (fun s => kernel e (a (t-s)) (a (t+s))) := by
    intro e he
    unfold kernel a w
    exact Continuous.div (f := fun s : ℝ => |Real.sin ((t-s)/2)| * |Real.sin ((t+s)/2)| + e^2)
      (g := fun s : ℝ => 2 * (|Real.sin ((t-s)/2)|^2 + e^2) * (|Real.sin ((t+s)/2)|^2 + e^2))
      (by fun_prop) (by fun_prop) (fun _ => by positivity)
  exact ((continuous_const.mul (v d hd)).sub (v _ (by positivity : 0 < 2*d))).div_const 3

theorem inv_K_per (d t : ℝ) : Function.Periodic (K d t) (2*π) := by
  intro s
  simp only [K,a,w,show (t-(s+2*π))/2 = (t-s)/2-π by ring,
    show (t+(s+2*π))/2 = (t+s)/2+π by ring,sin_add_pi,sin_sub_pi,abs_neg]

theorem inv_K_diff {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) (t s y : ℝ) :
    |K d t (s-y)-K d t s| ≤ |y| * (80 / d^2 * K d t s) := by
  have lip : ∀ x z : ℝ, |x-z| ≤ |y| → |a x - a z| ≤ |y| := by
    intro x z h
    apply (abs_abs_sub_abs_le _ _).trans
    apply (Real.abs_sin_sub_sin_le _ _).trans
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg y]
  rw [show |y| * (80 / d^2 * K d t s) = 80*|y|/d^2*K d t s by ring]
  exact K_translate hd hu (abs_nonneg _) (abs_sin_le_one _) (abs_nonneg _) (abs_sin_le_one _)
    (abs_nonneg _) (abs_nonneg _) (lip (t-(s-y)) (t-s) (by rw [show t-(s-y)-(t-s)=y by ring]))
    (lip (t+(s-y)) (t+s) (by rw [show t+(s-y)-(t+s)= -y by ring,abs_neg]))

theorem inverse_moment :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
       0 < h n ∧ 1000*h n ≤ (delta M n)^2 ∧ 0 < delta M n ∧ delta M n ≤ 1 ∧
       10^8*h n/(delta M n)^2 ≤ 1/100 ∧
       (∀ t s, |smooth (r n) (K (delta M n) t) s - K (delta M n) t s| ≤ K (delta M n) t s / 100) := by
  filter_upwards [eventually_ge_atTop (10^10:ℝ)] with M hM
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    (inv_delta_sq_tendsto M).eventually (gt_mem_nhds zero_lt_one)] with n hn hl hs
  change 1 ≤ Real.log n at hl
  have hm : 0 < M := by linarith
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have lp : 0 < Real.log n := by linarith
  have hp : 0 < h n := by unfold h; positivity
  have dp : 0 < delta M n := by unfold delta; positivity
  have eq : delta M n ^ 2 = M * h n * Real.log n := Real.sq_sqrt (by positivity)
  have low : 10^10*h n ≤ delta M n ^ 2 := by
    rw [eq]
    nlinarith [mul_le_mul_of_nonneg_right hM hp.le,mul_le_mul_of_nonneg_left hl (mul_pos hm hp).le]
  have d1 : delta M n ≤ 1 := by nlinarith
  have h1 : h n ≤ 1 := by nlinarith
  refine ⟨hp,by linarith,dp,d1,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  intro t s
  have pos : 0 < K (delta M n) t s :=
    (Kd_pos dp (show 0 ≤ a (t-s) from abs_nonneg _) (show 0 ≤ a (t+s) from abs_nonneg _)).trans_le (Kd_le_K dp (abs_nonneg _) (abs_nonneg _))
  have rp : 0 < r n := Real.exp_pos _
  have rs : r n < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hp)
  apply (inv_smooth_bound rp rs (poisson_continuous _ rp rs) (inv_K_cont dp t)
    (inv_K_per _ _) s _ (inv_K_diff dp d1 t s)).trans
  have logle : Real.log (4 / h n) ≤ Real.log n := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hp,h,mul_comm (n:ℝ),div_mul_cancel₀ _ np.ne']
    linarith
  have mom := (poisson_first_moment _ hp h1).trans
    (mul_le_mul_of_nonneg_left logle (by positivity))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mom
    (by positivity : 0 ≤ 80 / (delta M n)^2 * K (delta M n) t s))
    (by positivity : 0 ≤ 1/(2*π))).trans
  rw [eq]
  field_simp
  nlinarith [Real.pi_gt_three]
#print axioms inverse_moment
end Leb
