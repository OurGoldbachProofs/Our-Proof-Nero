import SymBase
open Filter Finset Topology
namespace SymPrime

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private theorem nth_from_count {k n : ℕ} (h : n.Prime) (hc : Nat.count Nat.Prime n = k-1) :
    p k = n := by
  unfold p
  rw [← hc]
  exact Nat.nth_count h

theorem p81 : p 81 = 419 := nth_from_count (by norm_num) (by decide +kernel)
theorem p82 : p 82 = 421 := nth_from_count (by norm_num) (by decide +kernel)
theorem p83 : p 83 = 431 := nth_from_count (by norm_num) (by decide +kernel)
theorem p84 : p 84 = 433 := nth_from_count (by norm_num) (by decide +kernel)
theorem p85 : p 85 = 439 := nth_from_count (by norm_num) (by decide +kernel)
theorem p86 : p 86 = 443 := nth_from_count (by norm_num) (by decide +kernel)
theorem p87 : p 87 = 449 := nth_from_count (by norm_num) (by decide +kernel)

noncomputable def logWindow (k : ℕ) : ℕ := if 8 ≤ k then ⌊Real.log k⌋₊ - 1 else 1

theorem logWindow84 : logWindow 84 = 3 := by
  have le : (4:ℝ) ≤ Real.log 84 := by
    apply (Real.le_log_iff_exp_le (by norm_num)).mpr
    have ep := Real.exp_one_lt_d9
    have he : Real.exp 4 = Real.exp 1 ^ 4 := by simpa using Real.exp_nat_mul 1 4
    rw [he]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le ep.le 4).trans (by norm_num)
  have lt : Real.log 84 < (5:ℝ) := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    have he : Real.exp 5 = Real.exp 1 ^ 5 := by simpa using Real.exp_nat_mul 1 5
    rw [he]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 5)
  have hm : ⌊Real.log 84⌋₊ = 4 := by
    apply (Nat.floor_eq_iff (by linarith : 0 ≤ Real.log 84)).mpr
    norm_num
    exact ⟨le,lt⟩
  norm_num [logWindow,hm]

#print axioms p84
#print axioms logWindow84
end SymPrime
