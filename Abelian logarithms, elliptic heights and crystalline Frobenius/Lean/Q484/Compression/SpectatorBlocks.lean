import Mathlib

namespace Q484.Compression

theorem spectator_blocks {η W X : Type*} [DecidableEq η] [DecidableEq W]
    (A : η → W → Matrix X X ℂ) :
    (Matrix.blockDiagonal (fun i => Matrix.blockDiagonal (A i))).submatrix
      (Equiv.prodAssoc X W η).symm (Equiv.prodAssoc X W η).symm =
      Matrix.blockDiagonal (fun p : W × η => A p.2 p.1) := by
  ext ⟨x,w,i⟩ ⟨y,v,j⟩
  by_cases hi : i = j <;> by_cases hw : w = v <;>
    simp [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, hi, hw, Prod.mk.injEq]

end Q484.Compression
