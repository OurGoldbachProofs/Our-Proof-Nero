import Mathlib

namespace Q484.Crystal
open HahnSeries

variable {L U P H : Type*} [Field L] [Field U] [Algebra L U]

theorem trace_order_regular (w : LaurentSeries L) :
    0 ≤ w.order ↔ ∀ i : ℤ, i < 0 → w.coeff i = 0 := by
  by_cases hw : w = 0
  · simp [hw]
  exact le_order_iff_forall hw

noncomputable def traceRegular (F : P → U →ₐ[L] LaurentSeries L) (S : Set P) :
    Subalgebra L U where
  carrier := {z | ∀ q ∉ S, 0 ≤ (F q z).order}
  algebraMap_mem' a q _ := by
    rw [(F q).commutes, trace_order_regular, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    intro i hi
    exact coeff_single_of_ne (by omega)
  zero_mem' q _ := by simp
  one_mem' q _ := by simp
  add_mem' {x y} hx hy q hq := by
    rw [map_add, trace_order_regular]
    intro i hi
    rw [coeff_add, (trace_order_regular _).mp (hx q hq) i hi,
      (trace_order_regular _).mp (hy q hq) i hi, add_zero]
  mul_mem' {x y} hx hy q hq := by
    rw [map_mul]
    by_cases nx : F q x = 0
    · simp [nx]
    by_cases ny : F q y = 0
    · simp [ny]
    rw [order_mul nx ny]
    exact add_nonneg (hx q hq) (hy q hq)

theorem trace_regular [Group H] [MulSemiringAction H U]
    (F : P → U →ₐ[L] LaurentSeries L) (o : P) (kernel : H → P)
    (shift : ∀ a : H, ∀ z : U, F (kernel a) z = F o (a • z))
    (global : ∀ z : U, (∀ q, 0 ≤ (F q z).order) → ∃ b : L, z = algebraMap L U b)
    (z : U) (hz : z ∈ traceRegular F (Set.range kernel))
    (inv : ∀ a : H, a • z = z)
    (reg : ∀ i : ℤ, i < 0 → (F o z).coeff i = 0) :
    ∃ b : L, z = algebraMap L U b := by
  apply global
  intro q
  by_cases hq : q ∈ Set.range kernel
  · obtain ⟨a,rfl⟩ := hq
    rw [shift, inv]
    exact (trace_order_regular _).mpr reg
  exact hz q hq

end Q484.Crystal
