import Q484.Curve.EllipticPoints

namespace Q484.Curve
open WeierstrassCurve.Affine
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {x y u v : K}
    (h : (descentCurve K).Nonsingular x y) (k : (descentCurve K).Nonsingular u v)
    (hne : ¬ (x = u ∧ y = (descentCurve K).negY u v))

local notation "s₀" => WeierstrassCurve.Affine.slope (descentCurve K) x u y v
local notation "w₀" => WeierstrassCurve.Affine.addX (descentCurve K) x u s₀

include h k hne

private theorem chord_slope :
    s₀ * (x-u) = y-v ∧ s₀ * (y+v) = x^2 + x*u + u^2 - 1 := by
  have hx := (descentCurveEquation x y).mp h.1
  have hu := (descentCurveEquation u v).mp k.1
  simp only [negY, descentCurve, zero_mul, sub_zero] at hne
  simp only [WeierstrassCurve.Affine.slope, negY, descentCurve, zero_mul, sub_zero]
  by_cases he : x = u
  · subst u
    have hn : y ≠ -v := fun e => hne ⟨rfl,e⟩
    have hv : y = v := (sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hu.symm)).resolve_right hn
    subst v
    have hd : y - -y ≠ 0 := sub_ne_zero.mpr hn
    rw [ite_eq_left rfl, ite_eq_right hn]
    constructor
    · ring
    · rw [show y + y = y - -y by ring, div_mul_cancel₀ _ hd]
      ring
  · rw [ite_eq_right he]
    have hd := sub_ne_zero.mpr he
    exact ⟨div_mul_cancel₀ _ hd, by
      apply mul_right_cancel₀ hd
      rw [mul_right_comm, div_mul_cancel₀ _ hd]
      linear_combination hx - hu⟩

/-- The monic intersection polynomial, retaining the repeated tangent root. -/
theorem kummerChordPolynomial (t : K) :
    (t-x)*(t-u)*(t-w₀) = t^3-t-(s₀*(t-x)+y)^2 := by
  obtain ⟨hs, hd⟩ := chord_slope h k hne
  have hx := (descentCurveEquation x y).mp h.1
  have hw : w₀ = s₀^2-x-u := by simp [addX, descentCurve]
  rw [hw]
  linear_combination hx + (t-x) * (hd - s₀ * hs)

/-- The convention at a root is governed by the derivative of the cubic. -/
theorem kummerChordDerivative (r : K) :
    (x-r)*(u-r) + (x-r)*(w₀-r) + (u-r)*(w₀-r) =
      3*r^2 - 1 - 2*s₀*(s₀*(r-x)+y) := by
  obtain ⟨hs, hd⟩ := chord_slope h k hne
  have hw : w₀ = s₀^2-x-u := by simp [addX, descentCurve]
  rw [hw]
  linear_combination hd - s₀ * hs

theorem kummerChord_root (r : K) (hr : r^3-r=0) :
    (x-r)*(u-r)*(w₀-r) = (s₀*(r-x)+y)^2 := by
  linear_combination -kummerChordPolynomial h k hne r - hr

theorem kummerChord : ∃ z : K, x*u*w₀ = z^2 := by
  refine ⟨s₀*(0-x)+y, ?_⟩
  simpa only [sub_zero] using kummerChord_root h k hne 0 (by simp)

theorem kummerChord_root_exception (r : K) (hr : r^3-r=0)
    (hz : x = r ∨ u = r ∨ w₀ = r) :
    (x-r)*(u-r) + (x-r)*(w₀-r) + (u-r)*(w₀-r) = 3*r^2-1 := by
  have ht := (kummerChord_root h k hne r hr).symm
  have hb : s₀*(r-x)+y = 0 := by
    apply sq_eq_zero_iff.mp
    rw [ht]
    rcases hz with e | e | e <;> rw [e] <;> simp
  rw [kummerChordDerivative h k hne, hb, mul_zero, sub_zero]

theorem kummerChord_left (hz : x = 0) : u*w₀ = -1 := by
  have he := kummerChord_root_exception h k hne 0 (by simp) (.inl hz)
  simpa [hz] using he

theorem kummerChord_right (hz : u = 0) : x*w₀ = -1 := by
  have he := kummerChord_root_exception h k hne 0 (by simp) (.inr (.inl hz))
  simpa [hz] using he

theorem kummerChord_sum (hz : w₀ = 0) : x*u = -1 := by
  have he := kummerChord_root_exception h k hne 0 (by simp) (.inr (.inr hz))
  rw [hz] at he
  simpa using he

end
end Q484.Curve




