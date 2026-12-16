import Q484.Smooth.ShiftBoundary

namespace Q484.Smooth

open Matrix

variable {N : ℕ} [NeZero N] {Y : Type*} [Fintype Y]

theorem cyclicIndex_reverse (i : Fin N) (u : ℤ) :
    cyclicIndex (cyclicIndex i u) (-u) = i := by
  have hn : 0 < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  apply Fin.ext
  change ((((((i.val : ℤ) + u) % (N : ℤ)).toNat : ℤ) + -u) % (N : ℤ)).toNat = i.val
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne'), Int.emod_add_emod,
    add_neg_cancel_right, Int.emod_eq_of_lt (by omega) (by omega)]
  simp

theorem cyclicShift_transpose (N : ℕ) [NeZero N] (u : ℤ) :
    (cyclicShift N u)ᵀ = cyclicShift N (-u) := by
  ext i j : 1
  have h : cyclicIndex j u = i ↔ cyclicIndex i (-u) = j := by
    constructor
    · rintro rfl
      exact cyclicIndex_reverse j u
    · rintro rfl
      simpa using cyclicIndex_reverse i (-u)
  simp [cyclicShift, h]

theorem columnBoundary_rank (E : Matrix Y Y ℂ) (X : Matrix Y (Fin N) ℂ) (u : ℤ)
    (h : ∀ i j : Fin N, (j.val : ℤ) = (i.val : ℤ) - u → ∀ y, (E * X) y i = X y j) :
    (E * X - X * cyclicShift N u).rank ≤ u.natAbs := by
  let f : ℤ → Y → ℂ := fun z y =>
    if hz : 0 ≤ z ∧ z < N then X y ⟨z.toNat, by omega⟩
    else (E * X) y (cyclicIndex (0 : Fin N) (z + u))
  have hf (i : Fin N) (y : Y) : f i.val y = X y i := by
    unfold f
    rw [dif_pos (by omega)]
    simp
  have hg (i : Fin N) (y : Y) : f ((i.val : ℤ) + -u) y = (E * X) y i := by
    unfold f
    split
    · symm
      apply h
      simp only [Int.toNat_of_nonneg (by omega : 0 ≤ (i.val : ℤ) + -u)]
      omega
    · have he : cyclicIndex (0 : Fin N) ((i.val : ℤ) + -u + u) = i := by
        apply Fin.ext
        rw [show (i.val : ℤ) + -u + u = i.val by omega]
        simp only [cyclicIndex, Fin.val_zero, Nat.cast_zero, zero_add]
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        simp
      rw [he]
  have ht := shiftBoundary_rank (N := N) (-u) f
  have hx : (Matrix.of fun (i : Fin N) y => f i.val y) = Xᵀ := by
    ext i y : 1
    exact hf i y
  have he : (Matrix.of fun (i : Fin N) y => f ((i.val : ℤ) + -u) y) = (E * X)ᵀ := by
    ext i y : 1
    exact hg i y
  rw [hx, he, Int.natAbs_neg] at ht
  rw [← Matrix.rank_transpose, Matrix.transpose_sub, Matrix.transpose_mul X,
    cyclicShift_transpose]
  exact ht

end Q484.Smooth
