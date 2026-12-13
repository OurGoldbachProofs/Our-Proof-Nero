import Mathlib

open Filter Real
namespace SymSieve

theorem nth_prime_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (Nat.nth Nat.Prime n : ℝ) ≤ C * n * Real.log n := by
  refine ⟨16,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 16] with n hn
  have h : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have h2 : (1:ℝ)/2 ≤ log 2 := by
    have a := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at a
    linarith
  have hl := h2.trans (Real.log_le_log (by norm_num) (show (2:ℝ) ≤ n by linarith))
  have ht : (8:ℝ) ≤ n * log n := by nlinarith
  let m := ⌊16 * (n:ℝ) * log n⌋₊
  have lo : 8 * (n:ℝ) * log n ≤ m := by
    have a : 16 * (n:ℝ) * log n < m + 1 := Nat.lt_floor_add_one _
    linarith
  have hi : (m:ℝ) ≤ 16 * n * log n := Nat.floor_le (by linarith)
  have hm : 7 ≤ m := by exact_mod_cast (show (7:ℝ) ≤ m by linarith)
  have lm : log m ≤ 3 * log n := by
    rw [show 3 * log (n:ℝ) = log ((n:ℝ)^3) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by linarith) (hi.trans ?_)
    have a : log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hp]
    calc
      _ ≤ (n : ℝ) * n * n := by gcongr <;> linarith
      _ = _ := by ring
  suffices Nat.nth Nat.Prime n ≤ m from (Nat.cast_le.mpr this).trans hi
  by_contra! lt
  have b : (Nat.primeCounting m : ℝ) ≤ n := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    exact_mod_cast (Nat.monotone_primeCounting' lt).trans_eq (Nat.primeCounting'_nth_eq n)
  have a := (Chebyshev.psi_ge_of_seven_le hm).trans (Chebyshev.psi_le_primeCounting_mul_log m)
  have c : (m:ℝ) * (1/2) ≤ (n:ℝ) * (3 * log n) :=
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)).trans
      (a.trans (mul_le_mul b lm (Real.log_nonneg (by linarith)) hp.le))
  linarith

#print axioms nth_prime_bound
end SymSieve
