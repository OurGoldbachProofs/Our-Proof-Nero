import Mathlib

namespace Q484.Crystal

open Polynomial WeierstrassCurve.Affine

variable {L : Type*} [Field L] [Infinite L]

theorem trace_singular_mul (W : WeierstrassCurve.Affine L) [W.IsElliptic]
    (a b c d e g : L) (ha : a ≠ 0) (hd : d ≠ 0)
    (h : ∀ x y : L,
      a * (y^2 + W.a₁*x*y + W.a₃*y - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)) =
      a*(y-g)^2 + b*(d*x+e)*(y-g) + (c-x)*(d*x+e)^2) : False := by
  let r := -e / d
  have hr : d*r+e = 0 := by
    unfold r
    rw [mul_div_cancel₀ _ hd, neg_add_cancel]
  have he : W.Equation r g := by
    rw [equation_iff']
    apply mul_left_cancel₀ ha
    rw [mul_zero]
    simpa [hr] using h r g
  have hy : 2*g + W.a₁*r + W.a₃ = 0 := by
    apply mul_left_cancel₀ ha
    rw [mul_zero]
    have h₁ := h r (g+1)
    have h₀ := h r g
    rw [hr] at h₁ h₀
    linear_combination h₁ - h₀
  have hp : C a * (C g ^ 2 + C W.a₁ * X * C g + C W.a₃ * C g -
      (X^3 + C W.a₂ * X^2 + C W.a₄ * X + C W.a₆)) =
      (C c - X) * (C d * X + C e)^2 := by
    apply Polynomial.funext
    intro x
    simpa using h x g
  have hx : W.a₁*g - (3*r^2 + 2*W.a₂*r + W.a₄) = 0 := by
    have hh := congrArg (fun P : L[X] => eval r (derivative P)) hp
    simp [derivative_mul, derivative_pow, hr, ha] at hh
    linear_combination hh
  exact ((nonsingular_iff' ..).mp (equation_iff_nonsingular.mp he)).2.elim
    (fun hn => hn hx) (fun hn => hn hy)

theorem trace_singular (W : WeierstrassCurve.Affine L) [W.IsElliptic]
    (a b c d e g : L) (ha : a ≠ 0) (hd : d ≠ 0)
    (h : ∀ x y : L,
      y^2 + W.a₁*x*y + W.a₃*y - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆) =
      (y-g)^2 + b/a*(d*x+e)*(y-g) + (c-x)/a*(d*x+e)^2) : False := by
  apply trace_singular_mul W a b c d e g ha hd
  intro x y
  rw [h x y]
  field_simp

end Q484.Crystal
