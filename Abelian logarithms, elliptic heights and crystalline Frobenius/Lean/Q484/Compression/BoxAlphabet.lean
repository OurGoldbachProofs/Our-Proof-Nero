import Q484.Compression.SpectatorLetters

namespace Q484.Compression
open Q484.Smooth
open scoped Kronecker

variable {R W X L Y V : Type*} [Fintype R] [DecidableEq R] [DecidableEq X]

noncomputable def boxAlphabet (N : ℕ)
    (B : L → (R → Fin N) → Matrix (X × W) (X × W) ℂ) :
    (Matrix (W × (R → Fin N)) (W × (R → Fin N)) ℂ ⊕ L) →
      Matrix ((X × W) × (R → Fin N)) ((X × W) × (R → Fin N)) ℂ :=
  Sum.elim (fun b => Matrix.of fun i j =>
    if i.1.1 = j.1.1 then b (i.1.2, i.2) (j.1.2, j.2) else 0)
    (fun l => Matrix.blockDiagonal (B l))

variable [DecidableEq W] {N : ℕ}

theorem box_passive (e : (X × (W × (R → Fin N))) ≃ Y)
    (T : V → Matrix X X ℂ) (u : L → (R → Fin N) → W → V)
    (b : Matrix (W × (R → Fin N)) (W × (R → Fin N)) ℂ) :
    let a := (Equiv.prodAssoc X W (R → Fin N)).trans e
    (boxAlphabet N (fun s i => spectatorAction W T (u s i)) (.inl b)).submatrix
      a.symm a.symm =
    ((1 : Matrix X X ℂ) ⊗ₖ b).submatrix e.symm e.symm := by
  intro a
  ext i j
  change (if (e.symm i).1 = (e.symm j).1 then b (e.symm i).2 (e.symm j).2 else 0) =
    (1 : Matrix X X ℂ) (e.symm i).1 (e.symm j).1 * b (e.symm i).2 (e.symm j).2
  rw [Matrix.one_apply]
  split <;> simp

theorem box_active (e : (X × (W × (R → Fin N))) ≃ Y)
    (T : V → Matrix X X ℂ) (u : L → (R → Fin N) → W → V) (l : L) :
    let a := (Equiv.prodAssoc X W (R → Fin N)).trans e
    (boxAlphabet N (fun s i => spectatorAction W T (u s i)) (.inr l)).submatrix
      a.symm a.symm =
    (Matrix.blockDiagonal (fun p : W × (R → Fin N) => T (u l p.2 p.1))).submatrix
      e.symm e.symm := by
  intro a
  exact congrArg (fun A => Matrix.submatrix A e.symm e.symm)
    (spectator_blocks (fun i w => T (u l i w)))

end Q484.Compression
