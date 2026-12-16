import Mathlib

namespace Q484.Crystal

open scoped TensorProduct

/-- The idempotent (1,0) obstructs an embedding even into a noncommutative
division ring. The splitting only has to be a ring isomorphism. -/
theorem split_no_embedding {R F D : Type*} [Ring R] [Field F] [DivisionRing D]
    (e : R ≃+* F × F) (f : R →+* D) : ¬ Function.Injective f := by
  intro hf
  let u : F × F := (1, 0)
  have hu : u * u = u := by ext <;> simp [u]
  let g := f.comp e.symm.toRingHom
  have hg : Function.Injective g := hf.comp e.symm.injective
  have hid : g u * (g u - 1) = 0 := by
    rw [mul_sub, ← map_mul, hu, mul_one, sub_self]
  rcases mul_eq_zero.mp hid with h | h
  · have hz : u = 0 := hg (h.trans (map_zero g).symm)
    exact one_ne_zero (congrArg Prod.fst hz : (1 : F) = 0)
  · have ho : u = 1 := hg ((sub_eq_zero.mp h).trans (map_one g).symm)
    exact zero_ne_one (congrArg Prod.snd ho : (0 : F) = 1)

theorem split_padic_no_embedding {K D : Type*} [Field K] [CharZero K]
    [DivisionRing D] (p : ℕ) [Fact p.Prime]
    (e : (K ⊗[ℚ] ℚ_[p]) ≃+* ℚ_[p] × ℚ_[p]) (f : (K ⊗[ℚ] ℚ_[p]) →+* D) :
    ¬ Function.Injective f :=
  split_no_embedding e f

end Q484.Crystal
