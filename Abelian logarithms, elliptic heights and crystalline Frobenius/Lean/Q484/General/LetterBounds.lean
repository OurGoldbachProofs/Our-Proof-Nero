import Q484.Spectral.PackedGauge

namespace Q484.General
open Q484.Spectral

variable {X Rep Core : Type} {copies : ℕ}

theorem letter_bound_of_error (A B E : Matrix X X ℂ) {a ε : ℝ}
    (he : A = B + E) (hA : ∀ x y, ‖A x y‖ ≤ a) (hE : ∀ x y, ‖E x y‖ ≤ ε)
    (x y : X) : ‖B x y‖ ≤ a + ε := by
  have h : B = A - E := by rw [he, add_sub_cancel_right]
  rw [h, Matrix.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add (hA x y) (hE x y))

variable [Fintype X] [DecidableEq Rep] [DecidableEq Core]

theorem letter_block_bound (blocks : Fin copies → Matrix Core Core ℂ)
    {c : ℝ} (hc : 0 ≤ c) (hblocks : ∀ i x y, ‖blocks i x y‖ ≤ c)
    (x y : Fin copies × (Rep × Core)) :
    ‖assignedBlocks (repeatedInput Rep blocks) x y‖ ≤ c := by
  by_cases h : x.1 = y.1
  · simp only [assignedBlocks, Matrix.of_apply, if_pos h]
    change ‖(1 : Matrix Rep Rep ℂ) x.2.1 y.2.1 * blocks x.1 x.2.2 y.2.2‖ ≤ c
    by_cases h' : x.2.1 = y.2.1
    · simpa [Matrix.one_apply, h'] using hblocks x.1 x.2.2 y.2.2
    · simp [Matrix.one_apply, h', hc]
  · simp [assignedBlocks, h, hc]

theorem letter_change_bound
    (U : Matrix X (Fin copies × (Rep × Core)) ℂ)
    (V : Matrix (Fin copies × (Rep × Core)) X ℂ)
    (B : Matrix X X ℂ) (blocks : Fin copies → Matrix Core Core ℂ)
    (D : Matrix (Fin copies × (Rep × Core)) (Fin copies × (Rep × Core)) ℂ)
    {u v b c : ℝ} (he : V * B * U = assignedBlocks (repeatedInput Rep blocks) + D)
    (hu : 0 ≤ u) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hU : ∀ x y, ‖U x y‖ ≤ u) (hV : ∀ x y, ‖V x y‖ ≤ v)
    (hB : ∀ x y, ‖B x y‖ ≤ b) (hblocks : ∀ i x y, ‖blocks i x y‖ ≤ c)
    (x y : Fin copies × (Rep × Core)) :
    ‖D x y‖ ≤ (Fintype.card X : ℝ)^2 * v * b * u + c := by
  have hd : D = V * B * U - assignedBlocks (repeatedInput Rep blocks) := by
    rw [he, add_sub_cancel_left]
  rw [hd, Matrix.sub_apply]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (letter_block_bound blocks hc hblocks x y))
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : X, (∑ _i : X, v * b) * u := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Matrix.mul_apply]
      refine (mul_le_mul_of_nonneg_left (hU j y) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) hu)
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hB i j) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hV x i) hb)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Q484.General
