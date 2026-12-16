import Q484.Corners.Permutation
import Q484.Corners.Global

noncomputable section
namespace Q484.Corners
open Q484.Compression

variable {X Λ I : Type*} [Fintype X] [DecidableEq X]
  [Fintype Λ] [DecidableEq Λ] [Fintype I] [DecidableEq I]

theorem fuse (e : I → Equiv.Perm Λ)
    (C D : Matrix (X × (Λ × I)) (X × (Λ × I)) ℂ)
    (cd : C * D = 1) (dc : D * C = 1) :
    let π := Equiv.prodCongr (Equiv.refl X) (labelPerm e)
    let L := C * finitePull π
    let R := finitePull π.symm * D
    L * R = 1 ∧ R * L = 1 ∧
    (∀ Z : Matrix I I ℂ, (∀ i j, Z i j ≠ 0 → e i = e j) →
      D * registerShift X (registerShift Λ Z) * C = registerShift X (registerShift Λ Z) →
      R * registerShift X (registerShift Λ Z) * L = registerShift X (registerShift Λ Z)) ∧
    ∀ (A : Λ × I → Matrix X X ℂ) (B : Matrix (X × (Λ × I)) (X × (Λ × I)) ℂ),
      B - L * Matrix.blockDiagonal A * R =
        B - C * Matrix.blockDiagonal (A ∘ labelPerm e) * D := by
  intro π L R
  refine ⟨?_,?_,?_,?_⟩
  · unfold L R
    rw [← Matrix.mul_assoc, Matrix.mul_assoc C, finitePull_inv, Matrix.mul_one, cd]
  · unfold L R
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (finitePull π.symm), dc, Matrix.mul_one]
    exact finitePull_inv π.symm
  · intro Z hz hs
    unfold L R
    rw [Matrix.mul_assoc (finitePull π.symm) D, ← Matrix.mul_assoc,
      Matrix.mul_assoc (finitePull π.symm), hs]
    exact labelPerm_shift_lift X e Z hz
  · intro A B
    have ht : finitePull π * Matrix.blockDiagonal A * finitePull π.symm =
        Matrix.blockDiagonal (A ∘ labelPerm e) := finitePull_blockDiagonal (labelPerm e) A
    unfold L R
    rw [← ht]
    simp only [Matrix.mul_assoc]

end Q484.Corners
