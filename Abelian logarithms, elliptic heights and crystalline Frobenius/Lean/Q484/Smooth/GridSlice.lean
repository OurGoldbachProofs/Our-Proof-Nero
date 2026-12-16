import Q484.Smooth.RetainedSlice
import Q484.Smooth.SliceEmbedding
import Q484.Smooth.Coordinate

namespace Q484.Smooth
open Q484.Compression
noncomputable section

abbrev testGrid (H m N : ℕ) := Fin H × (Fin m → Fin N)

variable (N s m H : ℕ)

def gridValue (x : ℝ) (t : Fin (m*s) × Bool) (p : testGrid H m N) : ℂ :=
  let a := (finProdFinEquiv (m := m) (n := s)).symm t.1
  (correctedHalf centeredLength (cosineDensity ⌊x^3/2⌋₊) (1/x) t.2
    ((2 : ℝ)^a.2.val * ((p.2 a.1).val / (N : ℝ))) : ℂ)

theorem grid_action (x : ℝ) (t : Fin (m*s) × Bool) :
    Matrix.diagonal (gridValue N s m H x t) * coordIn (gridEmbed N s m H) =
      coordIn (gridEmbed N s m H) * testStation N s m H x t :=
  coord_diag (gridEmbed N s m H) (gridValue N s m H x t)

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem grid_slice (x : ℝ) (L : Matrix I (testGrid H m N) ℂ)
    (R : Matrix (testGrid H m N) I ℂ) (h : R * L = 1) :
    slice (fun t => L * Matrix.diagonal (gridValue N s m H x t) * R) word
      (coordOut (gridEmbed N s m H) * R) (L * coordIn (gridEmbed N s m H)) =
      slice (testStation N s m H x) word 1 1 := by
  apply slice_restrict
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, h, Matrix.one_mul, coord_left]
  · intro t
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, h, Matrix.one_mul,
      Matrix.mul_assoc, grid_action, Matrix.mul_assoc]

end
end Q484.Smooth
