import LebMain
import LebReflect
import LebCheb
import LebExamplesDyadic
open Real Filter Topology Asymptotics
namespace Leb
theorem rate_zero : Tendsto rate atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => Real.log n ^ 2 * Real.exp (-Real.log n)) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [rate,div_eq_mul_inv, Real.exp_neg,Real.exp_log (show (0 : ℝ) < n by exact_mod_cast hn)]

theorem comparison_reduction (hne : PartEstimate @near) (hfa : PartEstimate @far) :
    Comparison := comparison_of_parts cheb_expansion (fun hn _ hx _ hd => split hn hx hd) hne hfa

theorem minimum_reduction (hc : Comparison) :
    (fun n => minimum n - (8 / π ^ 2 * Real.log n + constant)) =O[atTop] rate := by
  obtain ⟨C,hC⟩ := minimum_of_comparison cheb_expansion hc
  apply isBigO_iff.mpr
  refine ⟨C,?_⟩
  filter_upwards [hC] with n hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ rate n by unfold rate; positivity)]
  exact hn

theorem additive_reduction (hc : Comparison) :
    Tendsto (fun n => integral (zeros n) - minimum n) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hc
  have z := rate_zero.const_mul C
  rw [mul_zero] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z ?_ ?_
  · exact Eventually.of_forall (fun n => sub_nonneg.mpr (minimum_le_integral (zeros_interior n).good))
  filter_upwards [hC] with n hn
  obtain ⟨x,hx,e⟩ := minimum_attained n
  change integral (zeros n) - minimum n ≤ C * rate n
  linarith [hn x hx]

theorem relative_reduction (hc : Comparison) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Good x →
      (1 - ε) * integral (zeros n) ≤ integral x := by
  filter_upwards [(additive_reduction hc).eventually (gt_mem_nhds hε),
    eventually_gt_atTop (0:ℕ)] with n hn npos
  intro x hx
  have lower := mul_le_mul_of_nonneg_left
    (Examples.two_le_integral npos (zeros_interior n).1) hε.le
  change integral (zeros n) - minimum n < ε at hn
  linarith [minimum_le_integral hx]

#print axioms comparison_reduction
#print axioms relative_reduction
#print axioms minimum_reduction
end Leb
