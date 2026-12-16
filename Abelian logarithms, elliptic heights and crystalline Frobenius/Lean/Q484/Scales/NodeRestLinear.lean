import Mathlib

namespace Q484.Scales

theorem node_rest_linear {k : ℕ} (hk : 2 ≤ k) (B : ℕ) :
    B ≤ (1+B)^k-B^k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2+n = (n+1)+1 by omega, pow_succ, pow_succ B (n+1), mul_add, mul_one]
  have h₁ : B ≤ (1+B)^(n+1) :=
    (Nat.le_add_left B 1).trans (Nat.le_self_pow (Nat.succ_ne_zero n) _)
  have h₂ := Nat.mul_le_mul_right B (Nat.pow_le_pow_left (Nat.le_add_left B 1) (n+1))
  omega

end Q484.Scales
