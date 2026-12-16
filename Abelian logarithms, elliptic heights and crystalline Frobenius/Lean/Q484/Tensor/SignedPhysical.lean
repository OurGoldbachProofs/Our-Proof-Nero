import Q484.Tensor.PhysicalGauge
import Q484.Upper.SignedSum
import Q484.Smooth.KSlice

namespace Q484.Tensor
open Q484.Spectral Q484.Compression Q484.Smooth Q484.Upper
noncomputable section

def physicalSign (b : Bool) : ℂ →+* ℂ :=
  if b then RingHom.id ℂ else starRingEnd ℂ

def signedMatrix {X Y : Type} (b : Bool) (M : Matrix X Y ℂ) :=
  M.map (physicalSign b)

theorem signedMatrix_norm {X Y : Type} (b : Bool) (M : Matrix X Y ℂ) (i : X) (j : Y) :
    ‖signedMatrix b M i j‖ = ‖M i j‖ := by
  cases b <;> simp [signedMatrix, physicalSign]

variable {s d A ρ : ℕ} {I H G : Type} [Fintype I] [DecidableEq I]
  [Fintype H] [DecidableEq H]

private theorem signedBlocks (b : Bool) (c : Fin A → Matrix H H ℂ) :
    (assignedBlocks (repeatedInput I c)).map (physicalSign b) =
    assignedBlocks (repeatedInput I (fun a => signedMatrix b (c a))) := by
  ext i j : 1
  simp only [assignedBlocks, Matrix.of_apply, repeatedInput, Matrix.kronecker, Matrix.kroneckerMap,
    Matrix.one_apply, signedMatrix, Matrix.map_apply, apply_ite (physicalSign b),
    map_zero, map_one, map_mul]

private theorem signedProduct {X Y Z : Type} [Fintype Y] (b : Bool)
    (P : Matrix X Y ℂ) (Q : Matrix Y Z ℂ) :
    (P * Q).map (physicalSign b) = signedMatrix b P * signedMatrix b Q := by
  ext i j : 1
  simp only [signedMatrix, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

theorem signedPhysicalAt (model : G → Entry s d → ℂ) (bad : Finset G) (i : ↥bad × Bool)
    (c : Fin s × Bool → Fin A → Matrix H H ℂ)
    (P : Fin s × Bool → Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
    (Q : Fin s × Bool → Matrix (Fin ρ) (Fin A × (I × H)) ℂ)
    (L : Matrix (EndIndex s d) (Fin A × (I × H)) ℂ)
    (R : Matrix (Fin A × (I × H)) (EndIndex s d) ℂ)
    (h : model i.1.val = orbitSlice
      (fun u => assignedBlocks (repeatedInput I (c u)) + P u * Q u)
      (fun w => word (reversedBits s w)) L R) :
    signedArrays model bad i = orbitSlice
      (fun u => assignedBlocks (repeatedInput I (fun a => signedMatrix i.2 (c u a))) +
        signedMatrix i.2 (P u) * signedMatrix i.2 (Q u))
      (fun w => word (reversedBits s w)) (signedMatrix i.2 L)
        (signedMatrix i.2 R) := by
  funext x
  have he : signedArrays model bad i x = physicalSign i.2 (model i.1.val x) := by
    simp only [signedArrays, physicalSign]
    split <;> rfl
  rw [he, h]
  have hm := sliceK_map_add (physicalSign i.2)
    (fun u => assignedBlocks (repeatedInput I (c u)))
    (fun u => P u * Q u)
    (fun w => word (reversedBits s w)) L R (sliceIndex s d x)
  simp only [signedBlocks, signedProduct] at hm
  exact hm

theorem signedPhysical (model : G → Entry s d → ℂ) (bad : Finset G)
    (c : G → Fin s × Bool → Fin A → Matrix H H ℂ)
    (P : G → Fin s × Bool → Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
    (Q : G → Fin s × Bool → Matrix (Fin ρ) (Fin A × (I × H)) ℂ)
    (L : G → Matrix (EndIndex s d) (Fin A × (I × H)) ℂ)
    (R : G → Matrix (Fin A × (I × H)) (EndIndex s d) ℂ)
    (h : ∀ g ∈ bad, model g = orbitSlice
      (fun u => assignedBlocks (repeatedInput I (c g u)) + P g u * Q g u)
      (fun w => word (reversedBits s w)) (L g) (R g)) (i : ↥bad × Bool) :
    signedArrays model bad i = orbitSlice
      (fun u => assignedBlocks (repeatedInput I (fun a => signedMatrix i.2 (c i.1.val u a))) +
        signedMatrix i.2 (P i.1.val u) * signedMatrix i.2 (Q i.1.val u))
      (fun w => word (reversedBits s w)) (signedMatrix i.2 (L i.1.val))
        (signedMatrix i.2 (R i.1.val)) := by
  exact signedPhysicalAt model bad i (c i.1.val) (P i.1.val) (Q i.1.val)
    (L i.1.val) (R i.1.val) (h _ i.1.property)

end
end Q484.Tensor
