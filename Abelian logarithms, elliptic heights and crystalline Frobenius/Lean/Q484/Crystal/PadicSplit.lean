import Mathlib

namespace Q484.Crystal

open Polynomial

/-- The substitution x = 1 + 2y gives a simple root modulo every prime,
including 2. -/
theorem padic_sqrt_of_modEq (p : ℕ) [Fact p.Prime] (d : ℤ)
    (hd : d ≡ 1 [ZMOD (8 * (p : ℤ))]) : ∃ x : ℚ_[p], x ^ 2 = (d : ℚ_[p]) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hd.symm
  let c : ℤ := (p : ℤ) * (2 * k)
  have hc : ‖(c : ℤ_[p])‖ < 1 :=
    PadicInt.norm_intCast_lt_one_iff.mpr ⟨2 * k, rfl⟩
  let f : Polynomial ℤ := X * X + X - C c
  have h : ‖f.aeval (0 : ℤ_[p])‖ < ‖f.derivative.aeval (0 : ℤ_[p])‖ ^ 2 := by
    simpa [f, derivative_mul] using hc
  obtain ⟨y, hy, _⟩ := hensels_lemma h
  have hy' : y * y + y - (c : ℤ_[p]) = 0 := by simpa [f] using hy
  have hdc : d = 1 + 4 * c := by
    dsimp [c]
    linear_combination hk
  have hsq : (1 + 2 * y) ^ 2 = (d : ℤ_[p]) := by
    rw [hdc]
    push_cast
    linear_combination 4 * hy'
  refine ⟨((1 + 2 * y : ℤ_[p]) : ℚ_[p]), ?_⟩
  rw [← PadicInt.coe_pow, hsq, PadicInt.coe_intCast]

end Q484.Crystal
