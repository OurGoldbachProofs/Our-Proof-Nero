import Q473Plus.EnlargedImages

noncomputable section
namespace Q473Plus
open Matrix
variable {R N M Γ : Type*} [CommRing R] [Fintype N] [DecidableEq N]
  [Fintype M] [DecidableEq M] [Group Γ]

def addBlock (a : Matrix.GeneralLinearGroup N R) (b : Matrix.GeneralLinearGroup M R) :
    Matrix.GeneralLinearGroup (N ⊕ M) R where
  val := fromBlocks a.val 0 0 b.val
  inv := fromBlocks a.inv 0 0 b.inv
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

def blockRep (ρ : Γ →* Matrix.GeneralLinearGroup N R)
    (τ : Γ →* Matrix.GeneralLinearGroup M R) :
    Γ →* Matrix.GeneralLinearGroup (N ⊕ M) R where
  toFun x := addBlock (ρ x) (τ x)
  map_one' := by
    apply Units.ext
    simp [addBlock]
  map_mul' x y := by
    apply Units.ext
    simp [addBlock, fromBlocks_multiply]

def blockIn : Matrix (N ⊕ M) N R := Matrix.of fun i j => Sum.elim (fun k => (1 : Matrix N N R) k j) (fun _ => 0) i
def blockOut : Matrix N (N ⊕ M) R := Matrix.of fun i j => Sum.elim (fun k => (1 : Matrix N N R) i k) (fun _ => 0) j

theorem block_retract :
    (blockOut : Matrix N (N ⊕ M) R) * (blockIn : Matrix (N ⊕ M) N R) = 1 := by
  apply Matrix.ext
  intro i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, blockOut, blockIn, Matrix.one_apply]

theorem block_inc (a : Matrix.GeneralLinearGroup N R) (b : Matrix.GeneralLinearGroup M R) :
    (blockIn : Matrix (N ⊕ M) N R) * a.val = (addBlock a b).val * (blockIn : Matrix (N ⊕ M) N R) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  cases i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, blockIn, addBlock, Matrix.one_apply]

theorem block_pr (a : Matrix.GeneralLinearGroup N R) (b : Matrix.GeneralLinearGroup M R) :
    (blockOut : Matrix N (N ⊕ M) R) * (addBlock a b).val = a.val * (blockOut : Matrix N (N ⊕ M) R) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  cases j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, blockOut, addBlock, Matrix.one_apply]

end Q473Plus


