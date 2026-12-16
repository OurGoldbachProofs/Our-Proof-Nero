import Q484.PositiveSection.ZeroQUniform

namespace Q484.PositiveSection
theorem zeroQBounds {F I U : Type} [Field F]
    (q : U → MvPolynomial I F) (bits : U → ℕ) (bitsMax : ℕ)
    (B : ℝ) (hB : 0 ≤ B) (r₀ : U → ℝ) (r : ℝ) (hr : ∀ u, r₀ u ≤ r)
    (ha : ∀ u (τ : F →+* ℂ) m, ‖τ ((q u).coeff m)‖ ≤
      B * Real.exp (r₀ u) + 2 / (2:ℝ)^(bits u)) :
    ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤
      Real.exp (bitsMax * Real.log 2 + Real.log (max 1 (B * Real.exp r + 2))) := by
  intro ψ u m
  refine (ha u ψ m).trans ?_
  have h₁ : 2 / (2:ℝ)^(bits u) ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  refine (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hr u)) hB) h₁).trans ?_
  refine (le_max_right (1:ℝ) _).trans ?_
  rw [Real.exp_add,Real.exp_log (by positivity)]
  exact le_mul_of_one_le_left (by positivity)
    (Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))))

#print axioms zeroQBounds
end Q484.PositiveSection
