import Q484.Compression.MarkedGrid
import Q484.Compression.BlockPassive
import Q484.Compression.SpectatorBlocks
import Q484.Smooth.SpectatorAction

namespace Q484.Compression
open Q484.Smooth
open scoped Kronecker

variable {R W X L Y V : Type*} [Fintype R] [DecidableEq R] [DecidableEq W]
  [DecidableEq X] {N : ℕ} [NeZero N]

theorem spectator_active (e : (X × (W × (R → Fin N))) ≃ Y)
    (T : V → Matrix X X ℂ) (u : L → (R → Fin N) → W → V) (l : L) :
    let a := (Equiv.prodAssoc X W (R → Fin N)).trans e
    (blockAlphabet N (fun s i => spectatorAction W T (u s i)) (.inr l)).submatrix
      a.symm a.symm =
    (Matrix.blockDiagonal (fun p : W × (R → Fin N) => T (u l p.2 p.1))).submatrix
      e.symm e.symm := by
  intro a
  exact congrArg (fun A => Matrix.submatrix A e.symm e.symm)
    (spectator_blocks (fun i w => T (u l i w)))


theorem spectator_passive (e : (X × (W × (R → Fin N))) ≃ Y)
    (T : V → Matrix X X ℂ) (u : L → (R → Fin N) → W → V) (r : R → ℤ) :
    let a := (Equiv.prodAssoc X W (R → Fin N)).trans e
    (blockAlphabet N (fun s i => spectatorAction W T (u s i)) (.inl r)).submatrix
      a.symm a.symm =
    ((1 : Matrix X X ℂ) ⊗ₖ blockShiftLetter N W r).submatrix e.symm e.symm := by
  intro a
  exact congrArg (fun A => Matrix.submatrix A e.symm e.symm)
    (marked_reverse (Equiv.prodAssoc X W (R → Fin N)) _ _ (blockShiftLetter_prod N X W r))

end Q484.Compression
