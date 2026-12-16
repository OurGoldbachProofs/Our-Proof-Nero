import Q484.Compression.Model

noncomputable section
namespace Q484.Compression

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

def registerShift (X : Type*) [DecidableEq X] (Z : Matrix I I ℂ) : Matrix (X × I) (X × I) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then Z x.2 y.2 else 0

theorem local_commute (A : I → Matrix X X ℂ) (Z : Matrix I I ℂ)
    (h : ∀ i j, Z i j ≠ 0 → A i = A j) :
    Matrix.blockDiagonal A * registerShift X Z =
      registerShift X Z * Matrix.blockDiagonal A := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal,
    registerShift, Matrix.of_apply, ite_mul, mul_ite, zero_mul, mul_zero]
  by_cases hz : Z i j = 0
  · simp [hz]
  · simp [h i j hz, mul_comm]

theorem local_conjugation (A B : I → Matrix X X ℂ) (Z : Matrix I I ℂ)
    (h : ∀ i j, Z i j ≠ 0 → A i = A j) (hab : ∀ i, A i * B i = 1) :
    Matrix.blockDiagonal A * registerShift X Z * Matrix.blockDiagonal B =
      registerShift X Z := by
  rw [local_commute A Z h, Matrix.mul_assoc, ← Matrix.blockDiagonal_mul]
  have hu : Matrix.blockDiagonal (fun _ : I => (1 : Matrix X X ℂ)) = 1 := Matrix.blockDiagonal_one
  simp only [hab, hu, Matrix.mul_one]

end Q484.Compression

