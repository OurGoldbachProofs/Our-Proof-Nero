import Q484.Corners.Lift
import Q484.Corners.SubboxProduct

namespace Q484.Corners
open Q484.Compression Q484.Smooth

variable {k N : ℕ}

noncomputable def subboxInside (W : Type*) [DecidableEq W]
    (σ : Equiv.Perm (Fin k → Fin N)) (side : ℕ) (c : ℂ) :
    Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ :=
  Matrix.of fun i j => if ∀ r, (i.2 r).val / side = (j.2 r).val / side
    then insideMatrix W σ c i j else 0

theorem subboxInside_same {W : Type*} [DecidableEq W]
    (σ : Equiv.Perm (Fin k → Fin N)) (side : ℕ) (c : ℂ)
    (i j : W × (Fin k → Fin N)) (h : subboxInside W σ side c i j ≠ 0) :
    i.1 = j.1 ∧ ∀ r, (i.2 r).val / side = (j.2 r).val / side := by
  simp only [subboxInside, Matrix.of_apply, insideMatrix] at h
  split at h
  · rename_i hs
    split at h
    · rename_i he
      exact ⟨by rw [he], hs⟩
    · exact (h rfl).elim
  · exact (h rfl).elim

variable (T Λ W : Type*) [Fintype T] [DecidableEq T] [Fintype Λ] [DecidableEq Λ]
    [Fintype W] [DecidableEq W]

theorem subboxInside_rank (N side : ℕ) [NeZero N] (b : Fin k → ℤ) (c : ℂ)
    (hs : 0 < side) (hn : side ≤ N) :
    (registerShift T (registerShift Λ (insideMatrix W (shiftLetters N b) c)) -
     registerShift T (registerShift Λ (subboxInside W (shiftLetters N b) side c))).rank * side ≤
      Fintype.card (T × Λ × W × (Fin k → Fin N)) * (2 * ∑ r, (b r).natAbs) := by
  let bad := (Finset.univ : Finset W) ×ˢ subboxBadRows N side b
  have hr : (insideMatrix W (shiftLetters N b) c -
      subboxInside W (shiftLetters N b) side c).rank ≤ bad.card := by
    apply rank_sub_le_bad_card
    intro j hj i
    have hgood : ∀ r, ((shiftLetters N b j.2) r).val / side = (j.2 r).val / side := by
      intro r
      by_contra h
      exact hj (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        (mem_subboxBadRows N side b j.2).mpr ⟨r,h⟩⟩)
    by_cases he : i = (j.1, shiftLetters N b j.2)
    · subst i
      simp only [subboxInside, Matrix.of_apply, if_pos hgood]
    · simp [subboxInside, insideMatrix, he]
  have ht := (registerShift_rank_sub T (registerShift Λ (insideMatrix W (shiftLetters N b) c))
    (registerShift Λ (subboxInside W (shiftLetters N b) side c))).trans
    (Nat.mul_le_mul_left _ ((registerShift_rank_sub Λ _ _).trans (Nat.mul_le_mul_left _ hr)))
  refine (Nat.mul_le_mul_right side ht).trans ?_
  simpa only [bad, Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.mul_assoc]
    using Nat.mul_le_mul_left (Fintype.card T) (Nat.mul_le_mul_left (Fintype.card Λ)
      (Nat.mul_le_mul_left (Fintype.card W) (subboxBadRows_bound N side b hs hn)))

private theorem shift_sub_eq {I : Type*} (A B : Matrix I I ℂ) :
    registerShift T (A - B) = registerShift T A - registerShift T B := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [registerShift, h]

theorem subboxInside_rank_inner (N side : ℕ) [NeZero N] (b : Fin k → ℤ) (c : ℂ)
    (hs : 0 < side) (hn : side ≤ N) :
    (registerShift T (registerShift Λ (insideMatrix W (shiftLetters N b) c -
      subboxInside W (shiftLetters N b) side c))).rank * side ≤
      Fintype.card (T × Λ × W × (Fin k → Fin N)) * (2 * ∑ r, (b r).natAbs) := by
  rw [shift_sub_eq Λ, shift_sub_eq T]
  exact subboxInside_rank T Λ W N side b c hs hn

end Q484.Corners




