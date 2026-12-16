import Mathlib

namespace Q484.Smooth

/- Line 523. The data factor occurs twice in a slice and once in the
retained subarray. The natural-number half budget allows odd U. -/
abbrev sliceWords (m s : ℕ) := Fin (m*s) → Bool
abbrev sliceData (H m N s : ℕ) := Fin H × (Fin m → Fin (N / 2^s))

variable {H m N s U : ℕ}

theorem retainedDimension
    (h : 2^(m*s) * Fintype.card (sliceData H m N s) ≤ 2^(U/2)) :
    Fintype.card (sliceData H m N s × sliceWords m s) ≤ 2^(U/2) := by
  rw [Fintype.card_prod, Nat.mul_comm]
  simpa only [sliceWords, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

theorem sliceDimension
    (h : 2^(m*s) * Fintype.card (sliceData H m N s) ≤ 2^(U/2)) :
    Fintype.card (sliceWords m s × sliceData H m N s × sliceData H m N s) ≤ 2^U := by
  have hd : Fintype.card (sliceData H m N s) ≤ 2^(U/2) :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(m*s))).trans h
  rw [Fintype.card_prod, Fintype.card_prod, ← Nat.mul_assoc]
  have hw : Fintype.card (sliceWords m s) = 2^(m*s) := by
    simp [sliceWords, Fintype.card_fun]
  rw [hw]
  refine (Nat.mul_le_mul h hd).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

theorem sliceCost {C : ℝ} (hc : 0 ≤ C)
    (h : 2^(m*s) * Fintype.card (sliceData H m N s) ≤ 2^(U/2)) :
    (Fintype.card (sliceWords m s × sliceData H m N s × sliceData H m N s) : ℝ) * C
      ≤ (2 : ℝ)^U * C := by
  apply mul_le_mul_of_nonneg_right _ hc
  exact_mod_cast sliceDimension h

abbrev sliceEndpoint (H m N s : ℕ) := sliceData H m N s × sliceWords m s

theorem fullSliceBound {t : ℕ}
    (h : 2^(m*s) * Fintype.card (sliceData H m N s) ≤ 2^t) :
    Fintype.card (sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s)
      ≤ 2^(t+t+t) := by
  have hw : Fintype.card (sliceWords m s) = 2^(m*s) := by
    simp [sliceWords, Fintype.card_fun]
  have he : Fintype.card (sliceEndpoint H m N s) =
      2^(m*s) * Fintype.card (sliceData H m N s) := by
    unfold sliceEndpoint
    rw [Fintype.card_prod, hw, Nat.mul_comm]
  rw [Fintype.card_prod, Fintype.card_prod, hw, he]
  by_cases hz : Fintype.card (sliceData H m N s) = 0
  · simp [hz]
  have hs : 2^(m*s) ≤ 2^t :=
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)).trans h
  rw [pow_add, pow_add, Nat.mul_assoc (2^t)]
  exact Nat.mul_le_mul hs (Nat.mul_le_mul h h)

theorem fullSliceThird
    (h : 2^(m*s) * Fintype.card (sliceData H m N s) ≤ 2^(U/3)) :
    Fintype.card (sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s)
      ≤ 2^U :=
  (fullSliceBound h).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

theorem fullSliceHalf
    (h : 2^(m*s) * Fintype.card (sliceData H m N s) ≤ 2^(U/2)) :
    Fintype.card (sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s)
      ≤ 2^(2*U) :=
  (fullSliceBound h).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

end Q484.Smooth

