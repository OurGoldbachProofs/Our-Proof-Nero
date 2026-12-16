import Q484.Smooth.BlockFlatten

namespace Q484.Compression
open Q484.Smooth
open scoped Kronecker

variable {R : Type*} [Fintype R] [DecidableEq R]
    (N : ℕ) [NeZero N] (Y : Type*) [DecidableEq Y]

theorem blockShiftLetter_passive (u : R → ℤ) :
    blockShiftLetter N Y u = (1 : Matrix Y Y ℂ) ⊗ₖ
      ((1 : Matrix (R → Fin N) (R → Fin N) ℂ).submatrix (shiftLetters N u) id) := by
  ext ⟨y,r⟩ ⟨z,s⟩
  by_cases h : y = z <;> simp [blockShiftLetter, Matrix.one_apply, h]

theorem blockShiftLetter_prod (W : Type*) [DecidableEq W] (u : R → ℤ) :
    blockShiftLetter N (Y × W) u =
      ((1 : Matrix Y Y ℂ) ⊗ₖ blockShiftLetter N W u).submatrix
        (Equiv.prodAssoc Y W (R → Fin N)) (Equiv.prodAssoc Y W (R → Fin N)) := by
  ext ⟨⟨y,w⟩,r⟩ ⟨⟨z,v⟩,s⟩
  by_cases h : y = z <;> simp [blockShiftLetter, Matrix.one_apply, h]

theorem blockShiftLetter_passive_prod (W : Type*) [DecidableEq W] (u : R → ℤ) :
    blockShiftLetter N (Y × W) u =
      ((1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix W W ℂ) ⊗ₖ
        ((1 : Matrix (R → Fin N) (R → Fin N) ℂ).submatrix (shiftLetters N u) id))).submatrix
          (Equiv.prodAssoc Y W (R → Fin N)) (Equiv.prodAssoc Y W (R → Fin N)) := by
  rw [blockShiftLetter_prod N Y W u, blockShiftLetter_passive N W u]

end Q484.Compression
