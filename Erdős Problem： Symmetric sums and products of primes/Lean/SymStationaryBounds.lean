import SymStationaryShift
open Finset Filter
namespace SymPrime

theorem coordinate_bound (f : ℕ → ℝ) (mono : Monotone f) (pos : ∀ k, 0 ≤ f k)
    (growth : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, f n ≤ C * n * Real.log n)
    (j : ℤ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    (∑ k ∈ Ico N (2*N), |(f ((k:ℤ)+j).toNat - f k) / Real.log N|) ≤ (N:ℝ)*C := by
  obtain ⟨C,hC,h⟩ := growth
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  let S := fun N : ℕ => ∑ k ∈ Ico N (2*N), |(f ((k:ℤ)+j).toNat - f k) / Real.log N|
  let threshold := n + j.natAbs + 3
  let small := ∑ m ∈ range threshold, S m
  have s0 : ∀ i, 0 ≤ S i := fun i => sum_nonneg fun _ _ => abs_nonneg _
  have small0 : 0 ≤ small := sum_nonneg fun i _ => s0 i
  refine ⟨max small (12*C*j.natAbs), le_max_of_le_left small0, fun N => ?_⟩
  by_cases lt : N < threshold
  · by_cases nz : N = 0
    · simp [nz]
    have a : S N ≤ small := single_le_sum (f := S) (fun i _ => s0 i) (mem_range.mpr lt)
    exact a.trans ((le_mul_of_one_le_left small0 (show (1:ℝ) ≤ N by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)))
  have three : (3:ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by unfold threshold at lt; omega)
  have lp := Real.log_pos (show (1:ℝ) < N by linarith)
  have lg : Real.log ((3*N:ℕ):ℝ) ≤ 2*Real.log N := by
    push_cast
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num) three]
  simp_rw [abs_div,abs_of_pos lp]
  rw [← sum_div]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg N))
  apply (div_le_iff₀ lp).mpr
  refine (shift_abs_total f mono pos N j (by unfold threshold at lt; omega)).trans ?_
  have h' := (hn (3*N) (by unfold threshold at lt; omega)).trans
    (mul_le_mul_of_nonneg_left lg (by positivity))
  refine (mul_le_mul_of_nonneg_left h' (show 0 ≤ (2*j.natAbs:ℝ) by positivity)).trans ?_
  push_cast
  exact le_of_eq (by ring)
end SymPrime
