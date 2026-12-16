import Mathlib

namespace Q484.Scales

/-- A lower bound for the left endpoint of the integer window. -/
theorem primeWindow_lower {m L X bound : ℕ} (hL : 0 < L)
    (hX : X = m / L) (hm : bound * L ≤ m) : bound ≤ X := by
  rw [hX]
  exact (Nat.le_div_iff_mul_le hL).2 hm

/-- The open left endpoint absorbs the remainder of division. -/
theorem primeWindow_mul {m L X q : ℕ} (hL : 0 < L)
    (hX : X = m / L) (hlo : X < q) (hhi : q ≤ 2 * X) :
    m ≤ q * L ∧ q * L ≤ 2 * m := by
  subst X
  refine ⟨((Nat.div_lt_iff_lt_mul hL).1 hlo).le, ?_⟩
  calc
    q * L ≤ 2 * (m / L) * L := Nat.mul_le_mul_right L hhi
    _ = 2 * (m / L * L) := Nat.mul_assoc _ _ _
    _ ≤ 2 * m := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self m L)

/-- A window at scale Λ^w avoids both the small primes and p. -/
theorem primeWindow_pow {m Λ w X q y p : ℕ} (hΛ : 0 < Λ)
    (hX : X = m / Λ ^ w) (hm : max (2 * y) p * Λ ^ w ≤ m)
    (hlo : X < q) (hhi : q ≤ 2 * X) :
    max (2 * y) p ≤ X ∧ 2 * y < q ∧ p < q ∧
      m ≤ q * Λ ^ w ∧ q * Λ ^ w ≤ 2 * m := by
  have hL : 0 < Λ ^ w := pow_pos hΛ w
  have hbound := primeWindow_lower hL hX hm
  have hq := lt_of_le_of_lt hbound hlo
  exact ⟨hbound, (max_lt_iff.mp hq).1, (max_lt_iff.mp hq).2,
    primeWindow_mul hL hX hlo hhi⟩

end Q484.Scales
