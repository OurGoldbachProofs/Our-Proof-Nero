import Mathlib

/-! Mohajer, Example 7.7, equation (7.5), with differential dx/y. -/

namespace Q484.Katz

variable {K : Type*} [Field K] [CharZero K]

def shortG₂ (j : K) : K := 3 * j / (j - 1728)
def shortG₃ (j : K) : K := j / (j - 1728)
def shortDisc (j : K) : K := shortG₂ j ^ 3 - 27 * shortG₃ j ^ 2
def shortJ (j : K) : K := 1728 * shortG₂ j ^ 3 / shortDisc j

variable {j : K}

theorem short_algebraic (hj : IsAlgebraic ℚ j) :
    IsAlgebraic ℚ (shortG₂ j) ∧ IsAlgebraic ℚ (shortG₃ j) := by
  have h : j ∈ algebraicClosure ℚ K := mem_algebraicClosure_iff.mpr hj
  have h₃ : (3 : K) ∈ algebraicClosure ℚ K := by
    exact_mod_cast (algebraicClosure ℚ K).natCast_mem 3
  have h₁ : (1728 : K) ∈ algebraicClosure ℚ K := by
    exact_mod_cast (algebraicClosure ℚ K).natCast_mem 1728
  exact ⟨mem_algebraicClosure_iff.mp (div_mem (mul_mem h₃ h) (sub_mem h h₁)),
    mem_algebraicClosure_iff.mp (div_mem h (sub_mem h h₁))⟩

theorem shortDisc_eq (h1728 : j ≠ 1728) :
    shortDisc j = 46656 * j ^ 2 / (j - 1728) ^ 3 := by
  unfold shortDisc shortG₂ shortG₃
  have hd := sub_ne_zero.mpr h1728
  field_simp
  <;> ring

theorem shortDisc_ne_zero (h0 : j ≠ 0) (h1728 : j ≠ 1728) :
    shortDisc j ≠ 0 := by
  rw [shortDisc_eq h1728]
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h0))
    (pow_ne_zero _ (sub_ne_zero.mpr h1728))

theorem shortJ_eq (h0 : j ≠ 0) (h1728 : j ≠ 1728) : shortJ j = j := by
  unfold shortJ
  rw [div_eq_iff (shortDisc_ne_zero h0 h1728), shortDisc_eq h1728]
  unfold shortG₂
  rw [div_pow]
  ring

end Q484.Katz
