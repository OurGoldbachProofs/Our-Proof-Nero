import Mathlib

namespace Q484.Crystal

open WeierstrassCurve

variable {k : Type*} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]

theorem slice_a₃_ne_zero (h₂ : (2 : k) = 0) (h₁ : W.a₁ = 0) : W.a₃ ≠ 0 := by
  intro h₃
  apply W.isUnit_Δ.ne_zero
  have h₄ : (4 : k) = 0 := by linear_combination 2 * h₂
  simp [Δ, b₂, b₄, b₆, h₁, h₃, h₂, h₄]

theorem slice_a₄_ne_zero (h₃ : (3 : k) = 0)
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) (ha₂ : W.a₂ = 0) : W.a₄ ≠ 0 := by
  intro ha₄
  apply W.isUnit_Δ.ne_zero
  have h₂₇ : (27 : k) = 0 := by linear_combination 9 * h₃
  simp [Δ, b₂, b₄, ha₁, ha₂, ha₄, h₂₇]

theorem slice_a₆_ne_zero (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    (ha₂ : W.a₂ = 0) (ha₄ : W.a₄ = 0) : W.a₆ ≠ 0 := by
  intro ha₆
  apply W.isUnit_Δ.ne_zero
  simp [Δ, b₂, b₄, b₆, ha₁, ha₂, ha₃, ha₄, ha₆]

end Q484.Crystal
