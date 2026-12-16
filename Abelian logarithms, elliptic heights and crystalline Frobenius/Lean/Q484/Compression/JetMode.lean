import Q484.Compression.ModeBlocks

namespace Q484.Compression
open scoped Kronecker

variable {I A X L K J η : Type*} [Field K] [DecidableEq I] [DecidableEq A]

/-- Jet-dependent shifts share one reindexing. The small block is the
sum of all passive matrices weighted by the eigenvalues of this mode. -/
theorem jetModeBlocks_equiv [DecidableEq L] (E : I × A ≃ L) (s : Finset η)
    (d : η → A → K) (Q : η → Matrix X X K) :
    (∑ j ∈ s, Matrix.diagonal (fun p : L => d j (E.symm p).2) ⊗ₖ Q j).submatrix
      ((modeBlockEquiv I A X).trans (E.prodCongr (Equiv.refl X)))
      ((modeBlockEquiv I A X).trans (E.prodCongr (Equiv.refl X))) =
    Tensor.repeatedBlock I (Matrix.blockDiagonal fun a => ∑ j ∈ s, d j a • Q j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext ⟨⟨x,a⟩,i⟩ ⟨⟨y,b⟩,k⟩
    simp [Tensor.repeatedBlock, Matrix.blockDiagonal_apply]
  | @insert j s hj ih =>
    have hadd (B C : Matrix (L × X) (L × X) K) (e : (X × A) × I → L × X) :
        (B + C).submatrix e e = B.submatrix e e + C.submatrix e e := rfl
    simp only [Finset.sum_insert hj, hadd, modeBlocks_equiv, ih]
    ext ⟨⟨x,a⟩,i⟩ ⟨⟨y,b⟩,k⟩
    by_cases hi : i = k <;> by_cases ha : a = b <;>
      simp [Tensor.repeatedBlock, Matrix.blockDiagonal_apply, hi, ha]

theorem jetModeBlocks (I : Type*) [DecidableEq I] (s : Finset η)
    (d : η → A → K) (Q : η → Matrix X X K) :
    (∑ j ∈ s, Matrix.diagonal (fun p : I × A => d j p.2) ⊗ₖ Q j).submatrix
      (modeBlockEquiv I A X) (modeBlockEquiv I A X) =
    Tensor.repeatedBlock I (Matrix.blockDiagonal fun a => ∑ j ∈ s, d j a • Q j) :=
  jetModeBlocks_equiv (Equiv.refl (I × A)) s d Q

theorem jetModeTupleBlocks [Fintype J] (I : Type*) [DecidableEq I] (s : Finset η)
    (d : η → (J → A) → K) (Q : η → Matrix X X K) :
    (∑ j ∈ s, Matrix.diagonal (fun p : J → I × A => d j (fun k => (p k).2)) ⊗ₖ Q j).submatrix
      (modeTupleBlockEquiv J I A X) (modeTupleBlockEquiv J I A X) =
    Tensor.repeatedBlock (J → I) (Matrix.blockDiagonal fun a => ∑ j ∈ s, d j a • Q j) :=
  jetModeBlocks_equiv (modeTupleEquiv J I A) s d Q

end Q484.Compression
