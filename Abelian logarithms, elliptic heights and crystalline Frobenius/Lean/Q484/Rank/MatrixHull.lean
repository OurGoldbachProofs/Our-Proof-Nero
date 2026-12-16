import Mathlib

namespace Q484.Rank
variable (k : Type*) [Field k] {E ι : Type*} [Field E] [Algebra k E] [Fintype ι]

/-- The common kernel of all coefficient-field equations of the entry vector. -/
def matrixHull (x : ι → E) : Submodule k (ι → k) where
  carrier := {y | ∀ a : ι → k, (∑ i, algebraMap k E (a i) * x i) = 0 →
    (∑ i, a i * y i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro y z hy hz a ha
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hy a ha, hz a ha, add_zero]
  smul_mem' := by
    intro c y hy a ha
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (a _) c,
      ← Finset.mul_sum, hy a ha, mul_zero]

theorem matrixHull_mem (x : ι → E) (y : ι → k) :
    y ∈ matrixHull k x ↔ ∀ a : ι → k, (∑ i, algebraMap k E (a i) * x i) = 0 →
      (∑ i, a i * y i) = 0 := Iff.rfl

end Q484.Rank
