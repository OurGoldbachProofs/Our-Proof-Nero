import Mathlib

namespace Q484.MovingCompare

theorem proper_count (k d L : ℕ) (hL : 1 ≤ L) :
    (1+d*L)^k - (d*L)^k ≤ (1+d)^k * L^(k-1) := by
  suffices (1+d*L)^k ≤ (d*L)^k + (1+d)^k * L^(k-1) by omega
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ : (1+d*L)^k ≤ (1+d)^k * L^k := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by rw [add_mul,one_mul]; omega) _
    have h₂ : L^(k-1)*L ≤ L^k ∨ k = 0 := by
      by_cases h : k = 0
      · exact Or.inr h
      · left
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rcases h₂ with h | h
    · have h₃ := Nat.mul_le_mul_right (d*L) ih
      have h₄ := Nat.mul_le_mul_left ((1+d)^k*d) h
      rw [Nat.succ_sub_one, pow_succ, pow_succ, pow_succ]
      linarith only [h₁,h₃,h₄]
    · subst k
      simp <;> omega

end Q484.MovingCompare
