import Q484.Compression.Embedding
import Q484.Tensor.Block
import Q484.Spectral.PackedGauge

namespace Q484.Tensor
open Q484.Compression Q484.Spectral

noncomputable def assignedEquiv (H A I : Type*) [Fintype A] :
    ((H × A) × I) ≃ Fin (Fintype.card A) × (I × H) where
  toFun x := (Fintype.equivFin A x.1.2, x.2, x.1.1)
  invFun y := ((y.2.2, (Fintype.equivFin A).symm y.1), y.2.1)
  left_inv x := by simp
  right_inv y := by simp

theorem inclusion_conjugate_entry {X Y : Type*} [Fintype X] [DecidableEq Y]
    (e : X ↪ Y) (B : Matrix X X ℂ) (x z : X) :
    (inclusion e * B * (inclusion e).transpose) (e x) (e z) = B x z := by
  classical
  simp [Matrix.mul_apply, inclusion, Function.swap, e.injective.eq_iff]

variable {H A : Type*} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]

theorem repeatedBlock_assigned (I : Type*) [Fintype I] [DecidableEq I]
    (M : A → Matrix H H ℂ) :
    let e := assignedEquiv H A I
    inclusion e.toEmbedding * repeatedBlock I (Matrix.blockDiagonal M) *
      (inclusion e.toEmbedding).transpose =
      assignedBlocks (repeatedInput I (fun a => M ((Fintype.equivFin A).symm a))) := by
  intro e
  ext x y
  obtain ⟨⟨⟨i,a⟩,u⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨⟨j,b⟩,v⟩,rfl⟩ := e.surjective y
  have h := inclusion_conjugate_entry e.toEmbedding (repeatedBlock I (Matrix.blockDiagonal M))
    ((i,a),u) ((j,b),v)
  refine h.trans ?_
  by_cases hab : a = b <;> by_cases huv : u = v <;>
    simp [e, assignedEquiv, assignedBlocks, repeatedInput, Matrix.kronecker_apply,
      Matrix.one_apply, repeatedBlock, Matrix.blockDiagonal_apply, hab, huv]

theorem repeatedBlock_assigned_add (I : Type*) [Fintype I] [DecidableEq I]
    (M : A → Matrix H H ℂ) (C : Matrix ((H × A) × I) ((H × A) × I) ℂ) :
    let e := assignedEquiv H A I
    let P := inclusion e.toEmbedding
    P * (repeatedBlock I (Matrix.blockDiagonal M) + C) * P.transpose =
      assignedBlocks (repeatedInput I (fun a => M ((Fintype.equivFin A).symm a))) +
        P * C * P.transpose := by
  intro e P
  rw [Matrix.mul_add, Matrix.add_mul, repeatedBlock_assigned I M]

end Q484.Tensor

