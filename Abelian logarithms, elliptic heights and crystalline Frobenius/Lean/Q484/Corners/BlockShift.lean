import Q484.Corners.Lift
import Q484.Smooth.BlockFlatten

namespace Q484.Corners

open Q484.Compression Q484.Smooth

def boxEquiv (X Λ W I : Type*) : (X × Λ × W × I) ≃ (((X × Λ) × W) × I) where
  toFun p := (((p.1, p.2.1), p.2.2.1), p.2.2.2)
  invFun p := (p.1.1.1, p.1.1.2, p.1.2, p.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {X Λ W R L : Type*} [DecidableEq X] [DecidableEq Λ] [DecidableEq W]
  [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

/-- The alphabet used in WeightedInputs.data reads row shifts, whereas
insideMatrix sends each column to its translated row. -/
theorem boxShift_inl
    (B : L → (R → Fin N) → Matrix ((X × Λ) × W) ((X × Λ) × W) ℂ) (u : R → ℤ) :
    registerShift X (registerShift Λ (insideMatrix W (shiftLetters N u) 1)) =
      (blockAlphabet N B (.inl (-u))).submatrix
        (boxEquiv X Λ W (R → Fin N)) (boxEquiv X Λ W (R → Fin N)) := by
  rw [blockAlphabet, Sum.elim_inl, blockShiftLetter_neg]
  ext ⟨x,a,w,i⟩ ⟨y,b,z,j⟩
  by_cases hx : x = y <;> by_cases ha : a = b <;>
    simp [registerShift, insideMatrix, boxEquiv, Matrix.one_apply, hx, ha]

theorem boxShift_inl_neg
    (B : L → (R → Fin N) → Matrix ((X × Λ) × W) ((X × Λ) × W) ℂ) (u : R → ℤ) :
    registerShift X (registerShift Λ (insideMatrix W (shiftLetters N (-u)) 1)) =
      (blockAlphabet N B (.inl u)).submatrix
        (boxEquiv X Λ W (R → Fin N)) (boxEquiv X Λ W (R → Fin N)) := by
  simpa only [neg_neg] using boxShift_inl B (-u)

end Q484.Corners
