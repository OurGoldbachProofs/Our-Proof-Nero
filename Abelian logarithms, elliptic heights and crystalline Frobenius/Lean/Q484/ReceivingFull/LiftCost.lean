import Mathlib

namespace Q484.ReceivingFull

private theorem ceil_prime_bits (p H : ℝ) (hp : 1 < p) (hH : 0 ≤ H) :
    (⌈H / (Real.log p / Real.log 2)⌉₊ : ℝ) * Real.log p ≤ H * Real.log 2 + Real.log p := by
  have h := Real.log_pos hp
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [div_div_eq_mul_div]
  refine (mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hH h₂.le) h.le)).le h.le).trans ?_
  rw [add_mul, div_mul_cancel₀ _ h.ne', one_mul]

/-- Common denominator and archimedean cost of the two-factor lift. -/
theorem lift_log (p : ℕ) [hp : Fact p.Prime] (H P disc : ℝ) (hH : 0 ≤ H) (hP : 0 ≤ P) :
    let e := ⌈H / (Real.log p / Real.log 2)⌉₊
    let m := 2*e + ⌈40*(2*P) / (Real.log p / Real.log 2)⌉₊ + 1
    2 * (e:ℝ) * Real.log p ≤ 2 * (H * Real.log 2 + Real.log p) ∧
    (Real.exp disc * (p:ℝ)^m / (p:ℝ)^e)^2 ≤
      Real.exp (2 * (disc + (H + 80*P) * Real.log 2 + 3 * Real.log p)) := by
  intro e m
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have h₁ : (e:ℝ) * Real.log p ≤ H * Real.log 2 + Real.log p :=
    ceil_prime_bits p H hp' hH
  have h₂ := ceil_prime_bits p (40*(2*P)) hp' (by positivity)
  refine ⟨by linarith, ?_⟩
  have hpos : 0 < (p:ℝ) := by linarith
  have hpositive : 0 < (Real.exp disc * (p:ℝ)^m / (p:ℝ)^e)^2 := by positivity
  apply (Real.log_le_log_iff hpositive (Real.exp_pos _)).mp
  rw [Real.log_pow, Real.log_div (by positivity) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
    Real.log_pow, Real.log_exp]
  unfold m
  push_cast
  linarith

#print axioms lift_log
end Q484.ReceivingFull

