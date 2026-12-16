import Mathlib

namespace Q484.Curve

-- Lemma descent, lines 4533–4559. The displayed quotients certify divisibility.
theorem firstPoint {K : Type*} [Field K] (t : K) (h : t ^ 5 = t ^ 3 + 1) :
    (1 / t) ^ 2 = t ^ 3 - t := by
  have ht : t ≠ 0 := by
    intro hz
    simp [hz] at h
  field_simp
  linear_combination -h

def secondX {K : Type*} [CommRing K] (t : K) : K :=
  -3 - t + 5 * t ^ 2 + 4 * t ^ 3

def secondY {K : Type*} [CommRing K] (t : K) : K :=
  5 + 17 * t + 14 * t ^ 2 - t ^ 3 - 4 * t ^ 4

variable {K : Type*} [CommRing K] (t : K) (h : t ^ 5 = t ^ 3 + 1)
include h

theorem secondPoint : secondY t ^ 2 = secondX t ^ 3 - secondX t := by
  unfold secondY secondX
  linear_combination (-49 - 196*t - 308*t^2 - 224*t^3 - 64*t^4) * h

theorem secondPointSquares :
    secondX t = (t - 1) * (2 + 2*t + t^4)^2 ∧
    (secondX t - 1) * t * (t - 1) = (-2 - t + t^2)^2 ∧
    (secondX t + 1) * t = (-t - 2*t^2 - t^3 + t^4)^2 := by
  unfold secondX
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-1 - 3*t - t^2 + t^3 - t^4) * h
  · linear_combination 4 * h
  · linear_combination (2*t + 2*t^2 - t^3) * h

end Q484.Curve
