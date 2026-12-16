import Q484.Spectral.Packing

namespace Q484.Tensor
open Q484.Spectral Real

def packingRepeat (A U : ℕ) := max 1 (Nat.sqrt A / U^300)

theorem packingRepeat_pos (A U : ℕ) : 0 < packingRepeat A U :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem packingHeight_pos {A U : ℕ} (s : ℕ) (ha : 0 < A) :
    0 < packingBound A (packingRepeat A U) s := by
  have hp := (packing_capacity A _ s (packingRepeat_pos A U)).1
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he, mul_zero] at hp
  omega

theorem packed_axis {n : ℕ} (hn : 0 < n) :
    0 ≤ logb 2 (n:ℝ) ∧ (n:ℝ) ≤ exp (logb 2 (n:ℝ) * log 2) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < log 2 := log_pos (by norm_num)
  unfold logb
  exact ⟨div_nonneg (log_nonneg hn') hl.le, by
    rw [div_mul_cancel₀ _ hl.ne', exp_log (by positivity : 0 < (n:ℝ))]⟩

theorem packed_repeat_cost {A I U : ℕ} (ha : 0 < A) (hi : 0 < I)
    (h : A * I ≤ 2^U) :
    logb 2 ((packingRepeat A U : ℝ) * I) ≤ (U:ℝ) := by
  have hr : packingRepeat A U ≤ A :=
    max_le ha ((Nat.div_le_self _ _).trans (Nat.sqrt_le_self _))
  have hv : (packingRepeat A U : ℝ) * I ≤ (2:ℝ)^U := by
    exact_mod_cast (Nat.mul_le_mul_right I hr).trans h
  have hp := packingRepeat_pos A U
  unfold logb
  rw [div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)), ← Real.log_pow]
  exact log_le_log (by positivity) hv

end Q484.Tensor
