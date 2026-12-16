import Mathlib

namespace Q484.Compression

variable {m : ℕ}

/-- Section 2, identical actions on rectangles. Columns are the frequencies
in one character block, rows are the Taylor orders below m. -/
noncomputable def taylorVandermonde (nodes : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal (fun i : Fin m => (Nat.factorial i.val : ℂ)⁻¹) *
    (Matrix.vandermonde nodes).transpose

@[simp] theorem taylorVandermonde_apply (nodes : Fin m → ℂ) (i j : Fin m) :
    taylorVandermonde nodes i j = nodes j ^ i.val / (Nat.factorial i.val : ℂ) := by
  rw [taylorVandermonde, Matrix.diagonal_mul, Matrix.transpose_apply,
    Matrix.vandermonde_apply, div_eq_mul_inv, mul_comm]

theorem taylorVandermonde_det (nodes : Fin m → ℂ) :
    (taylorVandermonde nodes).det =
      (∏ i : Fin m, (Nat.factorial i.val : ℂ)⁻¹) *
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (nodes j - nodes i) := by
  rw [taylorVandermonde, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_transpose, Matrix.det_vandermonde]

theorem taylorVandermonde_det_ne_zero {nodes : Fin m → ℂ}
    (h : Function.Injective nodes) : (taylorVandermonde nodes).det ≠ 0 := by
  rw [taylorVandermonde, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_)
    (Matrix.det_vandermonde_ne_zero_iff.mpr h)
  intro i _
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.val))

theorem taylorVandermonde_isUnit {nodes : Fin m → ℂ} (h : Function.Injective nodes) :
    IsUnit (taylorVandermonde nodes) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (taylorVandermonde_det_ne_zero h))

end Q484.Compression
