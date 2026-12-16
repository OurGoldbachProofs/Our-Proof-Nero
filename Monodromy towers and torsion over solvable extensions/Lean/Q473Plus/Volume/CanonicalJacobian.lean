import Q473Plus.Volume.EulerChart

namespace Q473Plus.Volume.Cartier
open MvPolynomial

variable {d : ℕ}

/-- Clearing both boundary denominators in the logarithmic canonical
pullback gives an identity in the polynomial ring, even at crossings. -/
theorem canonical_jacobian (w : Fin d → Fin d → ℕ) (u : Fin d → ℂ) :
    (Matrix.of fun i j => pderiv j
      (toricCoordinates w X (fun k => C (u k)) i)).det *
        (∏ j, (X j : MvPolynomial (Fin d) ℂ)) =
    (∏ i, toricCoordinates w X (fun k => C (u k)) i) *
      (Matrix.of fun i j => (w i j : MvPolynomial (Fin d) ℂ)).det := by
  rw [← toricEuler_determinant w u, ← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal]
  exact mul_comm _ _

theorem canonical_jacobian_scalar (w : Fin d → Fin d → ℕ) (u : Fin d → ℂ) :
    (Matrix.of fun i j => pderiv j
      (toricCoordinates w X (fun k => C (u k)) i)).det *
        (∏ j, (X j : MvPolynomial (Fin d) ℂ)) =
    (∏ i, toricCoordinates w X (fun k => C (u k)) i) *
      ((Matrix.of fun i j => (w i j : ℤ)).det : MvPolynomial (Fin d) ℂ) := by
  rw [canonical_jacobian, Int.cast_det]
  apply congrArg (fun x : MvPolynomial (Fin d) ℂ =>
    (∏ i, toricCoordinates w X (fun k => C (u k)) i) * x)
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  simp

end Q473Plus.Volume.Cartier
