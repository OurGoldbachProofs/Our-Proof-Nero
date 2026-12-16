import Q484.Spectral.ReindexGauge

namespace Q484.General
open Q484.Spectral Matrix
variable {I X J : Type} [Fintype I] [DecidableEq I] [Fintype X]

theorem chain_index (e : X ≃ I) :
    let U := (1 : Matrix I I ℂ).submatrix id e
    let V := (1 : Matrix I I ℂ).submatrix e id
    U * V = 1 ∧
      (∀ A : Matrix I I ℂ, V * A * U = A.submatrix e e) ∧
      (∀ L : Matrix J I ℂ, L * U = L.submatrix id e) ∧
      (∀ R : Matrix I J ℂ, V * R = R.submatrix e id) := by
  intro U V
  have hu : U * V = 1 := by
    simpa [U, V] using
      (gaugeSubmatrixMul id e id (1 : Matrix I I ℂ) (1 : Matrix I I ℂ)).symm
  refine ⟨hu, ?_, ?_, ?_⟩
  · intro A
    ext i j : 1
    simp [V, U, Matrix.mul_apply, Matrix.one_apply, ite_mul, mul_ite]
  · intro L
    ext i j : 1
    simp [U, Matrix.mul_apply, Matrix.one_apply, mul_ite]
  · intro R
    ext i j : 1
    simp [V, Matrix.mul_apply, Matrix.one_apply, ite_mul]

end Q484.General
