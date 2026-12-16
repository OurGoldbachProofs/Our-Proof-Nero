import Q484.Smooth.GlobalShiftCommute
import Q484.Smooth.GlobalReorder

namespace Q484.Smooth
open Q484.Compression Matrix
variable {A X Λ I B : Type} [Fintype A] [DecidableEq A]
  [Fintype Λ] [DecidableEq Λ] [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

theorem globalShiftBoxes (f : B ≃ I)
    (U : Matrix X (A × Λ × I) ℂ) (V : Matrix (A × Λ × I) X ℂ)
    (C R : Matrix A A ℂ) (h : C * R = 1) (T : Matrix B B ℂ) :
    let e := (Equiv.refl A).prodCongr ((Equiv.refl Λ).prodCongr f)
    let left := (U * Matrix.blockDiagonal (fun _ : Λ × I => C)).submatrix id e
    let right := (Matrix.blockDiagonal (fun _ : Λ × I => R) * V).submatrix e id
    left * registerShift A (registerShift Λ T) * right =
      U * registerShift A (registerShift Λ (T.submatrix f.symm f.symm)) * V := by
  intro e left right
  let M := registerShift A (registerShift Λ (T.submatrix f.symm f.symm))
  have he : M.submatrix e e = registerShift A (registerShift Λ T) := by
    ext i j : 1
    simp [M,e,registerShift]
  unfold left right
  rw [← he, ← Spectral.gaugeSubmatrixMul id e e, ← Spectral.gaugeSubmatrixMul id e id]
  change (U * Matrix.blockDiagonal (fun _ : Λ × I => C) * M) *
    (Matrix.blockDiagonal (fun _ : Λ × I => R) * V) = U * M * V
  rw [← Matrix.mul_assoc, Matrix.mul_assoc U _ M, Matrix.mul_assoc U,
    globalShiftCommute C R h]

end Q484.Smooth
