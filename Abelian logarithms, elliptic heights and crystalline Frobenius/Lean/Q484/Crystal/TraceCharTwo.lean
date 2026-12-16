import Mathlib

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine

variable {L : Type*} [Field L] [CharP L 2] (E : WeierstrassCurve.Affine L) [E.IsElliptic]

theorem trace_char_two_a₃ (ha : E.a₁ = 0) : E.a₃ ≠ 0 := by
  intro hb
  have ht : (2 : L) = 0 := by simpa using CharP.cast_eq_zero L 2
  have hf : (4 : L) = 0 := by rw [show (4 : L) = 2*2 by ring, ht, zero_mul]
  apply E.isUnit_Δ.ne_zero
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, ha, hb, ht, hf]

variable [DecidableEq L]

omit [E.IsElliptic] in
private theorem trace_char_two_linear {x y : L} (h : E.Nonsingular x y)
    (ht : (2 : ℕ) • Point.some x y h = 0) : E.a₁ * x + E.a₃ = 0 := by
  rw [two_nsmul] at ht
  have e := eq_neg_of_add_eq_zero_left ht
  rw [Point.neg_some, Point.some.injEq, negY] at e
  have h2 : (2 : L) = 0 := by simpa using CharP.cast_eq_zero L 2
  linear_combination e.2 - y * h2

theorem trace_char_two :
    Finite {P : E.Point // (2 : ℕ) • P = 0} ∧
      Nat.card {P : E.Point // (2 : ℕ) • P = 0} ≤ 2 := by
  let test : E.Point → Bool
    | .zero => true
    | .some _ _ _ => false
  let i : {P : E.Point // (2 : ℕ) • P = 0} → Bool := fun P => test P.val
  have inj : Function.Injective i := by
    rintro ⟨(_ | ⟨x,y,h⟩),hp⟩ ⟨(_ | ⟨u,z,g⟩),hq⟩ e
    · rfl
    · cases e
    · cases e
    have hx := trace_char_two_linear E h hp
    have hu := trace_char_two_linear E g hq
    have ha : E.a₁ ≠ 0 := by
      intro ha
      exact trace_char_two_a₃ E ha (by simpa [ha] using hx)
    have ex : x = u := mul_left_cancel₀ ha (add_right_cancel (hx.trans hu.symm))
    subst u
    have hy := (equation_iff ..).mp h.1
    have hz := (equation_iff ..).mp g.1
    have hs : y^2 = z^2 := by linear_combination hy - hz - (y-z) * hx
    have ey : y = z := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h₁ | h₁
      · exact h₁
      have h2 : (2 : L) = 0 := by simpa using CharP.cast_eq_zero L 2
      linear_combination h₁ - z * h2
    subst z
    rfl
  refine ⟨Finite.of_injective i inj, ?_⟩
  simpa using Nat.card_le_card_of_injective i inj

end Q484.Crystal
