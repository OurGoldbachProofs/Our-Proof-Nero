import Mathlib

namespace Q484.Compression

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def properProjection (d : ι → ℕ) (J : ℕ) : Matrix ι ι K :=
  Matrix.diagonal fun i => if d i < J then 1 else 0

-- Lines 662–668. This identity does not need idempotence.
theorem trunc_error (P C M : Matrix ι ι K) :
    P * C * M * P - P * C * P * M * P = P * C * (1 - P) * M * P := by
  rw [mul_sub, mul_one, sub_mul, sub_mul]

private theorem trunc_rows_rank (A : Matrix ι ι K) (s : ι → Prop) [DecidablePred s]
    (hs : ∀ i j, ¬ s i → A i j = 0) :
    A.rank ≤ Fintype.card {i // s i} := by
  let L : Matrix ι {i // s i} K := Matrix.of fun i k => if i = k.val then 1 else 0
  let R : Matrix {i // s i} ι K := Matrix.of fun k j => A k.val j
  have h : A = L * R := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : s i
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : {i // s i})]
      · simp [L, R]
      · intro k _ hk
        have hne : i ≠ k.val := fun he => hk (Subtype.ext he.symm)
        simp [L, hne]
      · simp
    · rw [hs i j hi]
      symm
      apply Finset.sum_eq_zero
      intro k _
      have hne : i ≠ k.val := fun he => hi (he.symm ▸ k.property)
      simp [L, hne]
  rw [h]
  exact (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width

-- Lines 669–674. d and f are proper and full degrees. The transfer
-- condition is the degree constraint on nonzero substitution coefficients.
theorem trunc_error_rank (d f : ι → ℕ) (J width : ℕ)
    (C M R : Matrix ι ι K) (bound : ∀ i, f i ≤ width)
    (transfer : ∀ i j, C i j ≠ 0 → d j + f j ≤ d i + f i) :
    let P : Matrix ι ι K := properProjection d J
    ((P * C * M * P - P * C * P * M * P) * R).rank ≤
      Fintype.card {i // d i < J ∧ J ≤ d i + width} := by
  intro P
  rw [trunc_error]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  apply trunc_rows_rank
  intro i j h
  rw [mul_sub, mul_one, Matrix.sub_apply]
  simp only [P, properProjection, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : d i < J
  · by_cases hj : d j < J
    · simp [hi, hj]
    · have hz : C i j = 0 := by
        by_contra hn
        have ht := transfer i j hn
        have hb := bound i
        exact h ⟨hi, by omega⟩
      simp [hz]
  · simp [hi]

end Q484.Compression
