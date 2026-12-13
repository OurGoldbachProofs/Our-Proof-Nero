import Mathlib

open Finset Filter
namespace Gaps

theorem dyadic_bound (f : ℝ → (q : ℕ) → (ZMod q)ˣ → ℝ)
    (A : ℕ) (C : ℝ) (hc : 0 < C)
    (bound : ∀ x : ℝ, 3 ≤ x →
      ∑ q ∈ Icc 1 ⌊x ^ (1/3 : ℝ)⌋₊, ⨆ a, |f x q a| ≤ C * x / Real.log x ^ (A+1)) :
    ∀ᶠ N : ℕ in atTop,
      ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ (1/3 : ℝ)⌋₊, ⨆ a, |f (2*N) q a - f N q a| ≤
      (N : ℝ) / Real.log N ^ A := by
  filter_upwards [eventually_ge_atTop 3,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (3*C))] with N hn hl
  change 3*C ≤ Real.log N at hl
  have hn' : (3 : ℝ) ≤ N := by exact_mod_cast hn
  have hmul : (N : ℝ) ≤ 2*N := by linarith
  have hl' : 0 < Real.log N := by linarith
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < N) hmul
  have hidx : Icc 1 ⌊(N : ℝ) ^ (1/3 : ℝ)⌋₊ ⊆ Icc 1 ⌊(2*N : ℝ) ^ (1/3 : ℝ)⌋₊ :=
    Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow (by positivity) hmul (by norm_num)))
  calc
    _ ≤ ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ (1/3 : ℝ)⌋₊,
         ((⨆ a, |f (2*N) q a|) + (⨆ a, |f N q a|)) := by
      refine sum_le_sum fun q hq => ?_
      have : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
      refine ciSup_le fun a => (abs_sub _ _).trans ?_
      exact add_le_add (le_ciSup (Set.finite_range (fun a => |f (2*N) q a|)).bddAbove a)
        (le_ciSup (Set.finite_range (fun a => |f N q a|)).bddAbove a)
    _ ≤ C * (2*N) / Real.log (2*N) ^ (A+1) + C*N / Real.log N ^ (A+1) := by
      rw [sum_add_distrib]
      refine add_le_add ((sum_le_sum_of_subset_of_nonneg hidx ?_).trans (bound _ (by linarith)))
        (bound _ hn')
      intro q hq _
      have : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
      exact (abs_nonneg _).trans (le_ciSup (Set.finite_range (fun a => |f (2*N) q a|)).bddAbove (1 : (ZMod q)ˣ))
    _ ≤ C * (2*N) / Real.log N ^ (A+1) + C*N / Real.log N ^ (A+1) :=
      add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hl'.le hlog _)) _
    _ ≤ _ := by
      rw [← add_div, pow_succ, ← div_div, div_right_comm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ hl']
      nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) N)]

#print axioms dyadic_bound
end Gaps
