import Mathlib

namespace Q484.Signed

/-- Evaluation at the inverse Frobenius root r. -/
theorem signed_root_action {L : Type*} [Field L] (p a r x y : L)
    (hp : p ≠ 0) (h : p*r^2 - a*r + 1 = 0) :
    ((p-(a-1)^2)*x+(2-a)*y)*(-(r^2))+((2-a)*x+((1-p)/p)*y)*(p*r^3) =
      (1-r)^2*(x+r*y) := by
  have hr : r ≠ 0 := by
    intro hz
    simp [hz] at h
  have ha : a = (p*r^2 + 1)/r := by
    apply (eq_div_iff hr).mpr
    linear_combination -h
  rw [ha]
  field_simp
  ring

end Q484.Signed
