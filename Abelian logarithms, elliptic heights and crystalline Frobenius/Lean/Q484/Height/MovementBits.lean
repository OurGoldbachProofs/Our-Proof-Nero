import Mathlib

namespace Q484.Height

theorem movement_bits (d M : ℕ) :
    ∃ q : ℕ, ∀ r n m : ℕ, n + m = d →
      d * (2^r * (d * (M * (n.factorial * (2^r)^n * m)))) ≤ 2 ^ (q + r*(d+1)) := by
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt (d*d*M*d.factorial*d) (by decide : (1:ℕ) < 2)
  refine ⟨q, ?_⟩
  intro r n m h
  have hn : n ≤ d := by omega
  have hm : m ≤ d := by omega
  have hc : d*d*M*n.factorial*m ≤ 2^q :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.factorial_le hn)) hm).trans hq.le
  rw [pow_add, pow_mul]
  calc
    _ = d*d*M*n.factorial*m * (2^r)^(n+1) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul hc (pow_le_pow_right₀ (by positivity : 0 < (2:ℕ)^r)
      (Nat.succ_le_succ hn))

end Q484.Height
