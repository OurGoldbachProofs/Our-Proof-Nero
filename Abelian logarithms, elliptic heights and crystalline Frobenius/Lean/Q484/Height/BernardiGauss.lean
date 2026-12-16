import Mathlib

namespace Q484.Height

theorem bernardi_gauss {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (U V : K) :
    min 0 (min (v (U + V)) (v (U * V))) = min 0 (v U) + min 0 (v V) := by
  rw [v.map_mul]
  rcases le_or_gt 0 (v U) with hu | hu <;> rcases le_or_gt 0 (v V) with hv | hv
  · rw [min_eq_left hu, min_eq_left hv, zero_add,
      min_eq_left (le_min (v.map_le_add hu hv) (add_nonneg hu hv))]
  · rw [add_comm U V, v.map_add_eq_of_lt_left (hv.trans_le hu),
      min_eq_left (le_add_of_nonneg_left hu), min_eq_left hu, zero_add]
  · rw [v.map_add_eq_of_lt_left (hu.trans_le hv),
      min_eq_left (le_add_of_nonneg_right hv), min_eq_left hv, add_zero]
  · have h₁ : v U + v V ≤ v U := by
      simpa only [add_zero] using add_le_add (le_refl (v U)) hv.le
    have h₂ : v U + v V ≤ v V := by
      simpa only [zero_add] using add_le_add hu.le (le_refl (v V))
    rw [min_eq_right (v.map_le_add h₁ h₂), min_eq_right (h₁.trans hu.le),
      min_eq_right hu.le, min_eq_right hv.le]

end Q484.Height
