import Mathlib

namespace Q484.Crystal
open Polynomial WeierstrassCurve

variable {k : Type*} [Field k]

noncomputable def sliceLine (W : WeierstrassCurve k) (l : Fin 5) :
    WeierstrassCurve (Polynomial k) where
  a₁ := C W.a₁ + if l = 0 then X else 0
  a₂ := C W.a₂ + if l = 1 then X else 0
  a₃ := C W.a₃ + if l = 2 then X else 0
  a₄ := C W.a₄ + if l = 3 then X else 0
  a₆ := C W.a₆ + if l = 4 then X else 0

theorem sliceLine_four_delta (W : WeierstrassCurve k) :
    (sliceLine W 4).Δ = C W.Δ +
      C (-(W.b₂ ^ 3) + 36 * (W.b₂ * W.b₄ - 6 * W.b₆)) * X -
      C ((2 : k)^4 * 3^3) * X^2 := by
  norm_num [sliceLine, Δ, b₂, b₄, b₆, b₈, map_add, map_mul, map_sub, map_pow, map_neg, map_ofNat]
  ring

theorem sliceLine_four (W : WeierstrassCurve k) [W.IsElliptic] (h : W.c₄ ≠ 0) :
    (sliceLine W 4).c₄ ^ 3 ≠ C W.j * (sliceLine W 4).Δ := by
  have hj : W.j ≠ 0 := mt W.j_eq_zero_iff.mp h
  have hc : (sliceLine W 4).c₄ = C W.c₄ := by
    norm_num [sliceLine, c₄, b₂, b₄, map_add, map_mul, map_sub, map_pow, map_ofNat]
  intro he
  rw [hc, ← map_pow, sliceLine_four_delta] at he
  have h2 := congrArg (fun p : Polynomial k => p.coeff 2) he
  have h1 := congrArg (fun p : Polynomial k => p.coeff 1) he
  simp only [coeff_C_mul, coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_C] at h2 h1
  symm at h2 h1
  norm_num [hj, mul_eq_zero, pow_eq_zero_iff] at h2 h1
  have hz : (2 : k) = 0 ∨ (3 : k) = 0 := by
    rw [show (432 : k) = 2^4 * 3^3 by norm_num] at h2
    exact (mul_eq_zero.mp h2).imp (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp
      (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
  have hz6 : (6 : k) = 0 := by
    rw [show (6 : k) = 2 * 3 by norm_num]
    exact mul_eq_zero.mpr hz
  have hz36 : (36 : k) = 0 := by rw [show (36 : k) = 6 * 6 by norm_num, hz6, zero_mul]
  have hz24 : (24 : k) = 0 := by rw [show (24 : k) = 6 * 4 by norm_num, hz6, zero_mul]
  have hb : W.b₂ = 0 := by
    apply (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
    simpa [hz36] using h1
  apply h
  rw [c₄, hb, hz24]
  ring

theorem sliceLine_four_two (W : WeierstrassCurve k) [W.IsElliptic]
    (h2 : (2 : k) = 0) (h : W.a₁ ≠ 0) :
    (sliceLine W 4).c₄ ^ 3 ≠ C W.j * (sliceLine W 4).Δ := by
  apply sliceLine_four
  have h4 : (4 : k) = 0 := by rw [show (4 : k) = 2 * 2 by norm_num, h2, zero_mul]
  have h24 : (24 : k) = 0 := by rw [show (24 : k) = 2 * 12 by norm_num, h2, zero_mul]
  simp [c₄, b₂, h4, h24, h]

theorem sliceLine_four_three (W : WeierstrassCurve k) [W.IsElliptic]
    (h3 : (3 : k) = 0) (h1 : W.a₁ = 0) (h : W.a₂ ≠ 0) :
    (sliceLine W 4).c₄ ^ 3 ≠ C W.j * (sliceLine W 4).Δ := by
  apply sliceLine_four
  have h4 : (4 : k) = 1 := by rw [show (4 : k) = 3 + 1 by norm_num, h3, zero_add]
  have h24 : (24 : k) = 0 := by rw [show (24 : k) = 3 * 8 by norm_num, h3, zero_mul]
  simp [c₄, b₂, h4, h24, h1, h]

theorem sliceLine_four_short (W : WeierstrassCurve k) [W.IsElliptic]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (ha : W.a₁ = 0) (hb : W.a₂ = 0)
    (h : W.a₄ ≠ 0) :
    (sliceLine W 4).c₄ ^ 3 ≠ C W.j * (sliceLine W 4).Δ := by
  apply sliceLine_four
  have h24 : (24 : k) ≠ 0 := by
    rw [show (24 : k) = 2^3 * 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) h3
  simp [c₄, b₂, b₄, ha, hb, h24, h2, h]

end Q484.Crystal
