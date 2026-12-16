import Mathlib

namespace Q484.Height

variable (p : ℕ) [Fact p.Prime]

/-- The additive p-adic valuation, extended by infinity at zero. -/
noncomputable def bernardiVal : AddValuation ℚ (WithTop ℤ) :=
  AddValuation.of (fun x : ℚ => if x = 0 then ⊤ else (padicValRat p x : WithTop ℤ))
    (by simp) (by simp)
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      by_cases h : x + y = 0
      · simp [h]
      simp only [if_neg hx, if_neg hy, if_neg h]
      rcases le_total (padicValRat p x) (padicValRat p y) with hxy | hyx
      · exact (min_le_left _ _).trans (WithTop.coe_le_coe.mpr
          (padicValRat.le_padicValRat_add_of_le h hxy))
      · apply (min_le_right _ _).trans
        apply WithTop.coe_le_coe.mpr
        rw [add_comm x y]
        exact padicValRat.le_padicValRat_add_of_le (by rwa [add_comm]) hyx)
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp [hx, hy, padicValRat.mul hx hy])

theorem bernardiVal_eq (x : ℚ) (hx : x ≠ 0) :
    bernardiVal p x = (padicValRat p x : WithTop ℤ) := by
  simp [bernardiVal, hx]

@[simp] theorem bernardiVal_zero : bernardiVal p 0 = ⊤ := by
  simp [bernardiVal]

theorem bernardiVal_int_nonneg (x : ℤ) : 0 ≤ bernardiVal p (x : ℚ) := by
  by_cases h : (x : ℚ) = 0
  · rw [h, bernardiVal_zero]
    exact le_top
  rw [bernardiVal_eq p _ h, padicValRat.of_int, ← WithTop.coe_zero]
  exact WithTop.coe_le_coe.mpr (by simp [padicValInt])

end Q484.Height
