import Mathlib

namespace Q484.Crystal

variable {L : Type*} [Field L]

def jetDegree : Fin 5 → ℤ := ![-5, -4, -3, -2, 0]

noncomputable def jet (i : Fin 5) : LaurentSeries L →ₗ[L] L where
  toFun f := f.coeff (jetDegree i)
  map_add' _ _ := HahnSeries.coeff_add
  map_smul' _ _ := rfl

@[simp] theorem jet_apply (i : Fin 5) (f : LaurentSeries L) :
    jet i f = f.coeff (jetDegree i) := rfl

theorem traceLaurent_orders (X Y : LaurentSeries L)
    (hX : X.order = -2) (hY : Y.order = -3) (i : Fin 5) :
    (![X*Y,-X^2,Y,-X,-1] i).order = jetDegree i ∧
    ![X*Y,-X^2,Y,-X,-1] i ≠ 0 := by
  have nx : X ≠ 0 := by
    intro h
    simp [h] at hX
  have ny : Y ≠ 0 := by
    intro h
    simp [h] at hY
  fin_cases i <;> norm_num [jetDegree, HahnSeries.order_mul nx ny, HahnSeries.order_pow,
    HahnSeries.order_neg, HahnSeries.order_one, hX, hY, nx, ny, mul_ne_zero nx ny]

theorem traceLaurent_upper (X Y : LaurentSeries L)
    (hX : X.order = -2) (hY : Y.order = -3) :
    ∀ i j, i < j → jet i (![X*Y,-X^2,Y,-X,-1] j) = 0 := by
  intro i j hij
  have inc : ∀ a b : Fin 5, a < b → jetDegree a < jetDegree b := by decide
  rw [jet_apply]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [(traceLaurent_orders X Y hX hY j).1]
  exact inc i j hij

theorem traceLaurent_diag (X Y : LaurentSeries L)
    (hX : X.order = -2) (hY : Y.order = -3) :
    ∀ i, jet i (![X*Y,-X^2,Y,-X,-1] i) ≠ 0 := by
  intro i
  obtain ⟨ho, hn⟩ := traceLaurent_orders X Y hX hY i
  rw [jet_apply, ← ho]
  exact HahnSeries.coeff_order_eq_zero.not.mpr hn

end Q484.Crystal
