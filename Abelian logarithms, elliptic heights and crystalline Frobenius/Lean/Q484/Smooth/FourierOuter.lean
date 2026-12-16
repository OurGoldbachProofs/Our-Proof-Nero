import Q484.Smooth.GlobalShiftCommute

namespace Q484.Smooth
open Q484.Compression
set_option maxHeartbeats 2200000
variable {X T I Y : Type} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
    [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    (g : I ≃ Y) (U : Matrix X (T × Y) ℂ) (R : Matrix (T × Y) X ℂ)

theorem fourier_reorder (h : U * R = 1) :
    U.submatrix id ((Equiv.refl T).prodCongr g) *
      R.submatrix ((Equiv.refl T).prodCongr g) id = 1 := by
  rw [← h]
  ext i j : 1
  exact Fintype.sum_equiv ((Equiv.refl T).prodCongr g) _ _ fun _ => rfl

theorem fourier_outer (C D : Matrix T T ℂ) (h : C * D = 1) (L : Matrix I I ℂ) :
    let f := (Equiv.refl T).prodCongr g
    let V := (U * Matrix.blockDiagonal (fun _ : Y => C)).submatrix id f
    let A := (Matrix.blockDiagonal (fun _ : Y => D) * R).submatrix f id
    V * registerShift T L * A =
      U.submatrix id f * registerShift T L * R.submatrix f id := by
  intro f V A
  have hV : V = U.submatrix id f * Matrix.blockDiagonal (fun _ : I => C) := by
    ext x j : 1
    change (U * Matrix.blockDiagonal (fun _ : Y => C)) x (f j) = _
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp f]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.blockDiagonal_apply, f, Matrix.submatrix_apply]
  have hA : A = Matrix.blockDiagonal (fun _ : I => D) * R.submatrix f id := by
    ext j x : 1
    change (Matrix.blockDiagonal (fun _ : Y => D) * R) (f j) x = _
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp f]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.blockDiagonal_apply, f, Matrix.submatrix_apply]
  rw [hV, hA, ← Matrix.mul_assoc, Matrix.mul_assoc (U.submatrix id f) _ (registerShift T L),
    Matrix.mul_assoc (U.submatrix id f) (_ * registerShift T L), globalShiftCommute C D h]

end Q484.Smooth

