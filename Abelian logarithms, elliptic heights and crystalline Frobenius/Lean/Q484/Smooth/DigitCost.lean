import Q484.Smooth.MixedTranslate
import Q484.Smooth.DigitTranslate

namespace Q484.Smooth

theorem digitCost {k m : ℕ} (v : Fin k → ℤ) (h : ∀ i, (v i).natAbs ≤ m) :
    (∑ s : Finset (Fin k), ∑ r, (subsetShift v s r).natAbs) ≤ 2^k * (k*m) := by
  calc
    _ ≤ ∑ _s : Finset (Fin k), ∑ _r : Fin k, m := by
      apply Finset.sum_le_sum
      intro s _
      apply Finset.sum_le_sum
      intro r _
      by_cases hr : r ∈ s
      · simpa [subsetShift, hr] using h r
      · simp [subsetShift, hr]
    _ = _ := by simp [Fintype.card_finset]

theorem digitProductRank_scaled {Y : Type*} [Fintype Y] [DecidableEq Y]
    {k r N : ℕ} (A B : Fin k → Matrix Y Y ℂ)
    (h : ∀ j, (A j - B j).rank * N ≤ r) :
    ((List.ofFn A).prod - (List.ofFn B).prod).rank * N ≤ k*r := by
  by_cases hn : N = 0
  · simp [hn]
  have hp := Nat.pos_of_ne_zero hn
  have hd := digitProductRank A B (r := r / N)
    (fun j => (Nat.le_div_iff_mul_le hp).mpr (h j))
  refine (Nat.mul_le_mul_right N hd).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left k (Nat.div_mul_le_self r N)

end Q484.Smooth
