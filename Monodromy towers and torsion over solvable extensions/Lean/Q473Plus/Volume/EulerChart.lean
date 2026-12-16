import Q473Plus.Volume.LogJacobian

namespace Q473Plus.Volume.Cartier
open MvPolynomial

variable {d : ℕ}

noncomputable def toricEuler (j : Fin d) :
    Derivation ℂ (MvPolynomial (Fin d) ℂ) (MvPolynomial (Fin d) ℂ) :=
  (X j : MvPolynomial (Fin d) ℂ) • pderiv j

theorem toricEuler_coordinate (w : Fin d → Fin d → ℕ) (u : Fin d → ℂ)
    (i j : Fin d) :
    toricEuler j (toricCoordinates w X (fun k => C (u k)) i) =
      (w i j : MvPolynomial (Fin d) ℂ) * toricCoordinates w X (fun k => C (u k)) i := by
  apply log_coordinate_derivative
  · change X j * pderiv j (X j : MvPolynomial (Fin d) ℂ) = X j
    rw [pderiv_X_self, mul_one]
  · intro k h
    change X j * pderiv j (X k : MvPolynomial (Fin d) ℂ) = 0
    rw [pderiv_X_of_ne h, mul_zero]
  · intro k
    change X j * pderiv j (C (u k)) = 0
    rw [pderiv_C, mul_zero]

theorem toricEuler_determinant (w : Fin d → Fin d → ℕ) (u : Fin d → ℂ) :
    (Matrix.of fun i j => toricEuler j
      (toricCoordinates w X (fun k => C (u k)) i)).det =
    (∏ i, toricCoordinates w X (fun k => C (u k)) i) *
      (Matrix.of fun i j => (w i j : MvPolynomial (Fin d) ℂ)).det := by
  rw [← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  apply Matrix.ext
  intro i j
  rw [Matrix.diagonal_mul]
  exact (toricEuler_coordinate w u i j).trans (mul_comm _ _)

end Q473Plus.Volume.Cartier
