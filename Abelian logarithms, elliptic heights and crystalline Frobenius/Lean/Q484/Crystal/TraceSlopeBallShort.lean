import Q484.Crystal.AffineChart

namespace Q484.Crystal
open WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

noncomputable def traceSlopeBallZ (P : W.Point) : K :=
  affineCoords W P false / affineCoords W P true

theorem trace_slope_ball_short (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (P : W.Point) (hp : P ≠ 0) :
    (affineCoords W P true)^2 =
      (affineCoords W P false)^3 + W.a₄ * affineCoords W P false + W.a₆ := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    have he := h.1
    rw [equation_iff] at he
    change y^2 = x^3 + W.a₄*x + W.a₆
    simpa only [h₁,h₂,h₃,zero_mul,add_zero] using he

theorem trace_slope_ball_short_chart (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (P : W.Point) (hp : P ≠ 0) (hy : affineCoords W P true ≠ 0) :
    1 / affineCoords W P true = (traceSlopeBallZ W P)^3 +
      W.a₄ * traceSlopeBallZ W P * (1 / affineCoords W P true)^2 +
      W.a₆ * (1 / affineCoords W P true)^3 := by
  have h := trace_slope_ball_short W h₁ h₂ h₃ P hp
  unfold traceSlopeBallZ
  field_simp
  linear_combination h

theorem trace_slope_ball_z_neg (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (P Q : W.Point) (he : P = -Q) :
    traceSlopeBallZ W P + traceSlopeBallZ W Q = 0 := by
  subst P
  cases Q with
  | zero =>
    change (0 : K) / 0 + 0 / 0 = 0
    simp
  | some x y h =>
    change x / W.negY x y + x / y = 0
    rw [negY,h₁,h₃,zero_mul,sub_zero,sub_zero,div_neg_eq_neg_div,neg_add_cancel]

end Q484.Crystal



