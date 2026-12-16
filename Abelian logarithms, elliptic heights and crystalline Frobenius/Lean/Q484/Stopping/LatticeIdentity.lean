import Mathlib

namespace Q484.Stopping

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem lattice_identity (d f : κ → ℤ) (e : κ) {q L N j : ℤ}
    (hd : ∀ i, q * L * d i = N * ((if i = e then j else 0) + q * f i))
    (v : κ → ℤ) :
    q * L * (∑ i, d i * v i) = N * (j * v e + q * ∑ i, f i * v i) := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ i, N * ((if i = e then j * v i else 0) + q * (f i * v i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, hd i, mul_assoc, add_mul, ite_mul, zero_mul, mul_assoc]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp

end Q484.Stopping
