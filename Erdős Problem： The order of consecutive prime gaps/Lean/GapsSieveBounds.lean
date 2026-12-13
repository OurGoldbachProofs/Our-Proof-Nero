import GapsSieveBase
open Finset Filter
namespace Gaps.Sieve
variable {K W N : ℕ} {d : Fin K → ℕ}
theorem box_pos (hd : d ∈ box K W N) (i : Fin K) : 0 < d i :=
  (mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hd i)).1).1

theorem y_abs (hN : 1 < N) (hd : d ∈ box K W N) : |y N d| ≤ 1 := by
  unfold y
  rw [abs_mul, Finset.abs_prod]
  apply mul_le_one₀ _ (by positivity)
  · apply Finset.prod_le_one₀ (by intros; positivity)
    intro i _
    have hl := Real.log_nonneg (show (1:ℝ) ≤ d i by exact_mod_cast box_pos hd i)
    have hn := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
    have ha := varA_nonneg K
    unfold varG
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by simp; positivity) (by positivity)
  · unfold taper
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)

theorem y_nonneg (hN : 1 < N) (hd : d ∈ box K W N) : 0 ≤ y N d := by
  unfold y
  apply mul_nonneg (le_max_left _ _)
  apply prod_nonneg
  intro i _
  have hl := Real.log_nonneg (show (1:ℝ) ≤ d i by exact_mod_cast box_pos hd i)
  have hn := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have ha := varA_nonneg K
  unfold varG
  positivity

theorem y_nonzero (hN : 1 < N) (hd : d ∈ box K W N) (hy : y N d ≠ 0) :
    (∏ i, (d i : ℝ)) ≤ (N:ℝ)^(1/20:ℝ) := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hp : ∀ i, 0 < (d i : ℝ) := fun i => by exact_mod_cast box_pos hd i
  apply (Real.log_le_log_iff (prod_pos fun i _ => hp i) (by positivity)).mp
  rw [Real.log_prod (fun i _ => (hp i).ne'), Real.log_rpow (by positivity)]
  apply (div_le_iff₀ (Real.log_pos hn)).mp
  rw [Finset.sum_div]
  by_contra! bad
  apply hy
  unfold y taper
  rw [max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr bad.le) (by norm_num))), zero_mul]
end Gaps.Sieve
