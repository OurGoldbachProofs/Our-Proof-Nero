import Mathlib

namespace Q484.PositiveSection

theorem letterMixEntries {X K : Type*} [Fintype X] [Field K]
    {A B : Matrix X X K} {q size : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ size)
    (hc : (Fintype.card X : ℝ) ≤ q)
    (ha : ∀ (σ : K →+* ℂ) i j, ‖σ (A i j)‖ ≤ q)
    (hb : ∀ (σ : K →+* ℂ) i j, ‖σ (B i j)‖ ≤ size) :
    ∀ (σ : K →+* ℂ) i j, ‖σ ((A * B) i j)‖ ≤ q*q*size := by
  intro σ i j
  rw [Matrix.mul_apply, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : X, q * size := by
      apply Finset.sum_le_sum
      intro k _
      rw [map_mul, norm_mul]
      exact mul_le_mul (ha σ i k) (hb σ k j) (norm_nonneg _) hq
    _ = (Fintype.card X : ℝ) * (q * size) := by simp
    _ ≤ q * (q * size) := mul_le_mul_of_nonneg_right hc (mul_nonneg hq hs)
    _ = q*q*size := (mul_assoc _ _ _).symm

end Q484.PositiveSection
