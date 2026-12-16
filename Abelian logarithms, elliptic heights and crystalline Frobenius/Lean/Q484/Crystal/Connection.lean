import Mathlib

namespace Q484.Crystal

variable {K : Type*} [Field K]

/- §7.1. The constant coefficient of the completed square is b₆. -/
theorem shortEquation (a₁ a₂ a₃ a₄ a₆ x y c A B : K)
    (hc : 12*c = a₁^2 + 4*a₂)
    (hA : A = 12*c^2 - 2*(2*a₄ + a₁*a₃))
    (hB : B = 4*c^3 - A*c - (a₃^2 + 4*a₆))
    (he : y^2 + a₁*x*y + a₃*y = x^3 + a₂*x^2 + a₄*x + a₆) :
    (2*y + a₁*x + a₃)^2 = 4*(x+c)^3 - A*(x+c) - B := by
  linear_combination 4*he - x^2*hc + x*hA + hB

variable [CharZero K]

theorem connectionRates (A B A' B' α β : K)
    (hΔ : A^3 - 27*B^2 ≠ 0)
    (ha : α = (-A^2*A' + 18*B*B') / (4*(A^3 - 27*B^2)))
    (hb : β = (-6*A*B' + 9*A'*B) / (2*(A^3 - 27*B^2))) :
    A' = -4*α*A - 6*β*B ∧ B' = -6*α*B - β*A^2/3 := by
  have hα := (eq_div_iff (mul_ne_zero (by norm_num : (4 : K) ≠ 0) hΔ)).mp ha
  have hβ := (eq_div_iff (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hΔ)).mp hb
  constructor
  · apply mul_right_cancel₀ hΔ
    linear_combination A*hα + 3*B*hβ
  · apply mul_right_cancel₀ hΔ
    linear_combination (3*B/2)*hα + (A^2/6)*hβ

/-- Coefficients relative to dX/Y. The first equation clears 2Y²,
and the second eliminates df using the first row. -/
theorem connectionRows (A B A' B' X Y α β : K)
    (hE : Y^2 = 4*X^3 - A*X - B)
    (hA : A' = -4*α*A - 6*β*B)
    (hB : B' = -6*α*B - β*A^2/3) :
    A'*X + B' = 2*Y^2*(α - β*X + (4*β*X + 2*α)) -
      (2*β*X^2 + 2*α*X - A*β/3)*(12*X^2 - A) ∧
    -X*(α - β*X) = -A*β/12 + α*X -
      (2*β*X^2 + 2*α*X - A*β/3) + β*(12*X^2 - A)/4 := by
  rw [hA, hB, hE]
  constructor <;> ring

/-- Derivative of the cubic relation, including the ramification points Y=0. -/
theorem transportTangent (A B A' B' X Y α β b : K)
    (hE : Y^2 = 4*X^3 - A*X - B)
    (hA : A' = -4*α*A - 6*β*B)
    (hB : B' = -6*α*B - β*A^2/3) :
    2*Y*(β*(6*X^2 - A/2)*b - (3*α + 3*β*X)*Y) =
      (12*X^2 - A)*(β*Y*b - 2*β*X^2 - 2*α*X + A*β/3) - A'*X - B' := by
  rw [hA, hB]
  linear_combination -(6*α + 6*β*X)*hE

/-- Leibniz rule for replacing η by η+cω. -/
theorem longBasis (ω η c c' α β A a h : K)
    (ha : a = α - β*c)
    (hh : h = c' + 2*α*c - β*c^2 - A*β/12) :
    α*ω + β*η = a*ω + β*(η + c*ω) ∧
    -A*β/12*ω - α*η + c'*ω + c*(α*ω + β*η) =
      h*ω - a*(η + c*ω) := by
  rw [ha, hh]
  constructor <;> ring

theorem longTransport (x Y b c c' α β A a h b₄ : K)
    (ha : a = α - β*c)
    (hh : h = c' + 2*α*c - β*c^2 - A*β/12)
    (hA : A = 12*c^2 - 2*b₄) :
    β*Y*b - 2*β*(x+c)^2 - 2*α*(x+c) + A*β/3 - c' =
      β*Y*b - 2*β*x^2 - (2*a + 6*β*c)*x - h - β*b₄/2 ∧
    β*(6*(x+c)^2 - A/2)*b - (3*α + 3*β*(x+c))*Y =
      β*(6*x^2 + 12*c*x + b₄)*b - (3*a + 3*β*x + 6*β*c)*Y ∧
    (β*(x+c) - α)*b - β*Y/2 = (β*x - a)*b - β*Y/2 := by
  rw [ha, hh, hA]
  exact ⟨by ring, by ring, by ring⟩

end Q484.Crystal
