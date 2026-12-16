import Q484.Tensor.CompressedFactors
import Q484.Tensor.AssignedOrder
import Q484.Tensor.AssignedDigits

namespace Q484.Tensor
open Q484.Spectral Q484.Compression Q484.Smooth Q484.Upper
variable {s d A ρ : ℕ} {I H X : Type} [Fintype I] [DecidableEq I]
  [Fintype H] [DecidableEq H]

def physicalBits (f : Fin s × Bool → X) (i : Fin s) (b : Fin 2) : X :=
  f (i.rev, decide (b = 1))

noncomputable def physicalRow (L : Matrix (EndIndex s d) X ℂ) (x : Entry s d) :
    Matrix Unit X ℂ := Matrix.of fun _ j => L (x.1 2,x.2 1) j
noncomputable def physicalCol (R : Matrix X (EndIndex s d) ℂ) (x : Entry s d) :
    Matrix X Unit ℂ := Matrix.of fun j _ => R j (x.1 1,x.2 0)

/-- With the same bit permutation at both endpoints, the ascending physical
word is the reverse-ordered gauge product on the polynomial side. -/
theorem physical_gauge
    (c : Fin s × Bool → Fin A → Matrix H H ℂ)
    (P : Fin s × Bool → Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
    (Q : Fin s × Bool → Matrix (Fin ρ) (Fin A × (I × H)) ℂ)
    (L : Matrix (EndIndex s d) (Fin A × (I × H)) ℂ)
    (R : Matrix (Fin A × (I × H)) (EndIndex s d) ℂ)
    (x : Entry s d) :
    orbitSlice (fun u => assignedBlocks (repeatedInput I (c u)) + P u * Q u)
      (fun w => word (reversedBits s w)) L R x =
    (physicalRow L x * (gaugeProduct (assignedComplex (physicalBits c)
      (physicalBits P) (physicalBits Q) (x.1 0)) s * physicalCol R x)) () () := by
  have he := gaugeProduct_word (fun u => assignedBlocks (repeatedInput I (c u)) + P u * Q u)
    (x.1 0) (assignedComplex (physicalBits c) (physicalBits P) (physicalBits Q) (x.1 0))
    (by intro i; simp only [assignedComplex, stationAtBit_val, physicalBits])
  rw [he]
  simp only [orbitSlice, Function.comp_apply, slice, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, physicalRow, physicalCol, Matrix.of_apply]
  <;> rfl

end Q484.Tensor
