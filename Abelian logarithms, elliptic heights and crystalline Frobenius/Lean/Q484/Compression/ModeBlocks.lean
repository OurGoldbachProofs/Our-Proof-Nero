import Q484.Tensor.Block

namespace Q484.Compression
open scoped Kronecker

variable {I A X L K J : Type*}

def modeBlockEquiv (I A X : Type*) : ((X × A) × I) ≃ ((I × A) × X) where
  toFun p := ((p.2, p.1.2), p.1.1)
  invFun p := ((p.2, p.1.2), p.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

def modeTupleEquiv (J I A : Type*) : ((J → I) × (J → A)) ≃ (J → I × A) where
  toFun p j := (p.1 j, p.2 j)
  invFun p := (fun j => (p j).1, fun j => (p j).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Field K] [DecidableEq I] [DecidableEq A]

/-- A single reindexing works for every station with the same mode labels. -/
theorem modeBlocks_equiv [DecidableEq L] (E : I × A ≃ L) (d : A → K)
    (Q : Matrix X X K) :
    (Matrix.diagonal (fun p : L => d (E.symm p).2) ⊗ₖ Q).submatrix
      ((modeBlockEquiv I A X).trans (E.prodCongr (Equiv.refl X)))
      ((modeBlockEquiv I A X).trans (E.prodCongr (Equiv.refl X))) =
    Tensor.repeatedBlock I (Matrix.blockDiagonal fun a => d a • Q) := by
  ext ⟨⟨x,a⟩,i⟩ ⟨⟨y,b⟩,k⟩
  change (Matrix.diagonal (fun p : L => d (E.symm p).2) ⊗ₖ Q)
    (E (i,a),x) (E (k,b),y) = _
  by_cases hi : i = k <;> by_cases ha : a = b <;>
    simp [Matrix.kronecker_apply, Matrix.diagonal_apply, E.injective.eq_iff,
      Tensor.repeatedBlock, Matrix.blockDiagonal_apply, hi, ha, smul_eq_mul]

theorem modeBlocks (I : Type*) [DecidableEq I] (d : A → K) (Q : Matrix X X K) :
    (Matrix.diagonal (fun p : I × A => d p.2) ⊗ₖ Q).submatrix
      (modeBlockEquiv I A X) (modeBlockEquiv I A X) =
    Tensor.repeatedBlock I (Matrix.blockDiagonal fun a => d a • Q) :=
  modeBlocks_equiv (Equiv.refl (I × A)) d Q

def modeTupleBlockEquiv (J I A X : Type*) :
    ((X × (J → A)) × (J → I)) ≃ ((J → I × A) × X) :=
  (modeBlockEquiv (J → I) (J → A) X).trans
    ((modeTupleEquiv J I A).prodCongr (Equiv.refl X))

theorem modeTupleBlocks [Fintype J] (I : Type*) [DecidableEq I]
    (d : (J → A) → K) (Q : Matrix X X K) :
    (Matrix.diagonal (fun p : J → I × A => d (fun j => (p j).2)) ⊗ₖ Q).submatrix
      (modeTupleBlockEquiv J I A X) (modeTupleBlockEquiv J I A X) =
    Tensor.repeatedBlock (J → I) (Matrix.blockDiagonal fun a => d a • Q) :=
  modeBlocks_equiv (modeTupleEquiv J I A) d Q

end Q484.Compression
