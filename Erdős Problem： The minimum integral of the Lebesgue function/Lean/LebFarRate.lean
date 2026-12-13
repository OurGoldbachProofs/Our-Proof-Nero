import LebBase
open Filter Real
namespace Leb

theorem far_rate (U V W : ℝ) (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : 0 ≤ W) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, 2*U*(V*Real.log n*(W*h n)) +
      U^2*((W*h n*Real.log n)^2 * (V*(Real.log n)^2)) ≤ C*rate n := by
  have ht : Tendsto (fun n : ℕ => Real.log n ^ 4 * Real.exp (-Real.log n)) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨20*U*V*W + 100*U^2*V*W^2, ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  simp only [Real.exp_neg,Real.exp_log hn'] at hn
  unfold rate h
  have bound := mul_le_mul_of_nonneg_left (le_of_lt hn)
    (show 0 ≤ 100 * U^2 * V * W^2 * (Real.log n ^ 2 / n) by positivity)
  simp only [div_eq_mul_inv] at bound ⊢
  linarith only [bound]
#print axioms far_rate
end Leb
