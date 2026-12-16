import Mathlib

namespace Q484.Crystal

theorem trace_order_minimal {L I : Type*} [Field L]
    (s : Finset I) (f : I → LaurentSeries L) (i : I) (hi : i ∈ s) (hne : f i ≠ 0)
    (hmin : ∀ j ∈ s, j ≠ i → f j = 0 ∨ (f i).order < (f j).order) :
    ∑ j ∈ s, f j ≠ 0 := by
  classical
  apply HahnSeries.ne_zero_of_coeff_ne_zero (g := (f i).order)
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single i]
  · exact HahnSeries.coeff_order_eq_zero.not.mpr hne
  · intro j hj hji
    rcases hmin j hj hji with hz | hlt
    · rw [hz, HahnSeries.coeff_zero]
    · exact HahnSeries.coeff_eq_zero_of_lt_order hlt
  · exact fun h => (h hi).elim

end Q484.Crystal
