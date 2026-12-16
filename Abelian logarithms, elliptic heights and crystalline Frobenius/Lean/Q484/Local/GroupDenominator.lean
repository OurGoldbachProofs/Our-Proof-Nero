import Mathlib

namespace Q484.Local

/-- The inverse norm of a positive integer is its p-primary part. -/
theorem padic_integer_inverse_le (p : ℕ) [Fact p.Prime] {L : Type*}
    [NormedField L] [NormedAlgebra ℚ_[p] L] {n : ℕ} (hn : 0 < n) :
    ‖(n : L)‖⁻¹ ≤ (n : ℝ) := by
  have he : ‖(n : L)‖ = ‖(n : ℚ_[p])‖ := by
    simpa only [map_natCast] using (norm_algebraMap' L (n : ℚ_[p]))
  rw [he, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn.ne'),
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  have hdiv : p ^ multiplicity p n ∣ n := (multiplicity_dvd_iff_le hn.ne').mpr le_rfl
  exact_mod_cast Nat.le_of_dvd hn hdiv

/-- One radius for all receiving places, including p = 2. -/
theorem groupDenominator {F W : Type*} [Field F] (K : W → Type*)
    [∀ w, NormedField (K w)] [∀ w, Algebra F (K w)]
    (p : ℕ) [Fact p.Prime] [∀ w, NormedAlgebra ℚ_[p] (K w)] (T c B : ℕ) :
    ∀ w, ‖algebraMap F (K w) ((T.factorial : F)^c * (2 : F)^B)‖⁻¹ ≤
      (T.factorial : ℝ)^c * (2 : ℝ)^B := by
  intro w
  have hn : 0 < T.factorial ^ c * 2 ^ B := Nat.mul_pos
    (pow_pos (Nat.factorial_pos _) _) (pow_pos (by decide) _)
  simpa only [map_mul, map_pow, map_natCast, map_ofNat, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat] using padic_integer_inverse_le p (L := K w) hn

end Q484.Local
