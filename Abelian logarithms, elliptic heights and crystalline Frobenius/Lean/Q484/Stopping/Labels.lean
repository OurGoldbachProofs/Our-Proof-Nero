import Mathlib

namespace Q484.Stopping

variable (κ : Type*) [Fintype κ] [DecidableEq κ]

/-- L1236. All possible integral labels, including the zero label when L > 0. -/
def frequencyLabels (L : ℕ) : Finset (κ → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ioo (-(L : ℤ)) (L : ℤ)

theorem mem_frequencyLabels (L : ℕ) (f : κ → ℤ) :
    f ∈ frequencyLabels κ L ↔ ∀ i, |f i| < (L : ℤ) := by
  simp only [frequencyLabels, Fintype.mem_piFinset, Finset.mem_Ioo, abs_lt]

theorem frequencyLabels_card (L : ℕ) :
    (frequencyLabels κ L).card ≤ (2 * L) ^ Fintype.card κ := by
  rw [frequencyLabels, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Int.card_Ioo]
  exact Nat.pow_le_pow_left (by omega) _

/-- The label budget ht in conditioned_sampling. For fixed dimension the
threshold on log m holds eventually. -/
theorem frequencyLabels_budget (L m : ℕ) (B : ℝ) (hm : 1 ≤ m)
    (hlog : (2 : ℝ) ^ Fintype.card κ ≤ Real.log m)
    (hL : (L : ℝ) ^ Fintype.card κ ≤ Real.sqrt (Real.sqrt m))
    (hB : B ≤ Real.sqrt (Real.sqrt m)) :
    ((frequencyLabels κ L).card : ℝ) * B ≤ (m : ℝ) * Real.log m := by
  have hc : ((frequencyLabels κ L).card : ℝ) ≤
      (2 : ℝ) ^ Fintype.card κ * (L : ℝ) ^ Fintype.card κ := by
    rw [← mul_pow]
    exact_mod_cast frequencyLabels_card κ L
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : Real.sqrt m ≤ (m : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ m by positivity)]
  calc
    _ ≤ ((2 : ℝ) ^ Fintype.card κ * Real.sqrt (Real.sqrt m)) *
        Real.sqrt (Real.sqrt m) :=
      (mul_le_mul_of_nonneg_left hB (by positivity)).trans
        (mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hL
          (by positivity))) (by positivity))
    _ = Real.sqrt m * (2 : ℝ) ^ Fintype.card κ := by
      rw [mul_assoc, ← sq, Real.sq_sqrt (Real.sqrt_nonneg _), mul_comm]
    _ ≤ _ := mul_le_mul hs hlog (by positivity) (by positivity)

end Q484.Stopping

