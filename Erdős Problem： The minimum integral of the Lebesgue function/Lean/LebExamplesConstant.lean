import LebExamplesLimit
import LebExamplesCorrection
open Real Filter
open scoped Real BigOperators Topology
noncomputable section
namespace Leb.Examples

set_option maxHeartbeats 2500000 in
theorem correctedPartial_sixteen :
    1.74816 < correctedPartial 16 ∧ correctedPartial 16 < 1.74821 := by
  have h₁₆ := Real.log_pow 2 4
  have step1 := log_step (t := 1) (by norm_num) 6
  have step2 := log_step (t := 2) (by norm_num) 4
  have step3 := log_step (t := 3) (by norm_num) 3
  have step4 := log_step (t := 4) (by norm_num) 2
  have step5 := log_step (t := 5) (by norm_num) 2
  have step6 := log_step (t := 6) (by norm_num) 2
  have step7 := log_step (t := 7) (by norm_num) 2
  have step8 := log_step (t := 8) (by norm_num) 2
  have step9 := log_step (t := 9) (by norm_num) 2
  have step10 := log_step (t := 10) (by norm_num) 2
  have step11 := log_step (t := 11) (by norm_num) 2
  have step12 := log_step (t := 12) (by norm_num) 2
  have step13 := log_step (t := 13) (by norm_num) 2
  have step14 := log_step (t := 14) (by norm_num) 2
  have step15 := log_step (t := 15) (by norm_num) 2
  norm_num [correctedPartial, Finset.sum_range_succ] at *
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem correctedPartial_bounds :
    correctedPartial 16 - 1/(4*(16:ℝ)^3) ≤ constant * π^2/8 ∧
    constant * π^2/8 ≤ correctedPartial 16 := by
  have h : ∀ n : ℕ, 1 ≤ n → 0 ≤ correctedPartial n - correctedPartial (n+1) ∧
      correctedPartial n - correctedPartial (n+1) ≤
        1/(4*(n:ℝ)^3) - 1/(4*((n:ℝ)+1)^3) := by
    intro n hn
    rw [correctedPartial_diff hn]
    exact correction_step (t := n) (by exact_mod_cast hn)
  have upper : AntitoneOn correctedPartial (Set.Ici 1) :=
    antitoneOn_nat_Ici_of_succ_le (fun n hn => sub_nonneg.mp (h n hn).1)
  have lower : MonotoneOn (fun n : ℕ => correctedPartial n - 1/(4*(n:ℝ)^3)) (Set.Ici 1) := by
    apply monotoneOn_nat_Ici_of_le_succ
    intro n hn
    push_cast
    linarith only [(h n hn).2]
  have lim := correctedPartial_limit.sub (correction_small 4 (by norm_num) 3 (by decide))
  rw [sub_zero] at lim
  constructor
  · apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop 16] with n hn
    simpa using lower (show 16 ∈ Set.Ici (1:ℕ) by decide)
      (show n ∈ Set.Ici (1:ℕ) from by exact le_trans (by decide : 1 ≤ 16) hn) hn
  · apply le_of_tendsto correctedPartial_limit
    filter_upwards [eventually_ge_atTop 16] with n hn
    exact upper (show 16 ∈ Set.Ici (1:ℕ) by decide)
      (show n ∈ Set.Ici (1:ℕ) from by exact le_trans (by decide : 1 ≤ 16) hn) hn

theorem constant_bounds : 1.41695 < constant ∧ constant < 1.41705 := by
  obtain ⟨h₁,h₂⟩ := correctedPartial_sixteen
  obtain ⟨h₃,h₄⟩ := correctedPartial_bounds
  have hl := pow_lt_pow_left₀ Real.pi_gt_d6 (by norm_num) (by decide : (2:ℕ) ≠ 0)
  have hu := pow_lt_pow_left₀ Real.pi_lt_d6 Real.pi_pos.le (by decide : (2:ℕ) ≠ 0)
  constructor
  · apply lt_of_mul_lt_mul_right _ (sq_nonneg π)
    linarith
  · apply lt_of_mul_lt_mul_right _ (sq_nonneg π)
    linarith
#print axioms constant_bounds
end Leb.Examples
