import Mathlib

namespace Q484.Crystal

variable {O R : Type*} [Ring O] [Ring R] [Algebra ℚ R]

/-- Cancelling a nonzero central integer does not require R to be
a domain. The image of the denominator is a unit in any rational algebra. -/
theorem cm_commute_cancel_integer (a y : R) (n : ℤ) (hn : n ≠ 0)
    (h : Commute a ((n : R) * y)) : Commute a y := by
  have hu : IsUnit (n : R) := by
    have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    simpa only [map_intCast] using (isUnit_iff_ne_zero.mpr hq).map (algebraMap ℚ R)
  change a * y = y * a
  apply hu.mul_left_cancel
  rw [← mul_assoc, (Int.cast_commute n a).eq, mul_assoc, ← mul_assoc (n : R) y a]
  exact h.eq

theorem cm_order_commute (i : O →+* R)
    (clear : ∀ y : R, ∃ n : ℤ, n ≠ 0 ∧ ∃ x : O, i x = (n : R) * y)
    (π : O) (descent : ∀ x : O, ∃ m : ℕ, 0 < m ∧ Commute (π ^ m) x)
    (y : R) : ∃ m : ℕ, 0 < m ∧ Commute (i π ^ m) y := by
  obtain ⟨n, hn, x, hx⟩ := clear y
  obtain ⟨m, hm, h⟩ := descent x
  refine ⟨m, hm, cm_commute_cancel_integer _ _ n hn ?_⟩
  rw [← hx, ← map_pow]
  exact h.map i

theorem cm_order_commute_image (i : O →+* R)
    (clear : ∀ y : R, ∃ n : ℤ, n ≠ 0 ∧ ∃ x : O, i x = (n : R) * y)
    (π : O) (descent : ∀ x : O, ∃ m : ℕ, 0 < m ∧ Commute (π ^ m) x)
    (φ : R) (hφ : i π = φ) :
    ∀ y : R, ∃ m : ℕ, 0 < m ∧ Commute (φ ^ m) y := by
  rw [← hφ]
  exact cm_order_commute i clear π descent

end Q484.Crystal
