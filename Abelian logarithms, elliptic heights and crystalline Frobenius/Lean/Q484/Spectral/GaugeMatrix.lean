import Q484.Spectral.Gauge

namespace Q484.Spectral

open Polynomial

/- Paper lines 4879–4891. Rows are destination indices, columns source
indices. The input matrix stores the assigned coefficient or zero. -/
variable {K : Type*} [Field K] {r B : ℕ}

noncomputable def gaugeWeight (x : K) (j : ℤ) (u : Fin r × Fin B) : K :=
  x ^ (-2 * (u.1.val : ℤ) * u.2.val + j * (u.1.val : ℤ)^2)

theorem gaugeWeight_inverse (x : K) (hx : x ≠ 0) (j : ℤ) :
    Matrix.diagonal (gaugeWeight (r := r) (B := B) x j) *
      Matrix.diagonal (fun u => (gaugeWeight x j u)⁻¹) = 1 := by
  ext u v
  rw [Matrix.diagonal_mul]
  by_cases h : u = v
  · subst v
    simp [gaugeWeight, zpow_ne_zero _ hx]
  · simp [h]

noncomputable def gaugeMatrix (r : ℕ) (b : Matrix (Fin B) (Fin B) K) :
    Matrix (Fin r × Fin B) (Fin r × Fin B) K[X] :=
  Matrix.of fun u v => if u.1 = v.1 then
    gaugePolynomial u.1.val v.2.val u.2.val (b u.2 v.2) else 0

theorem gaugeMatrix_zero (r : ℕ) (b : Matrix (Fin B) (Fin B) K) :
    (gaugeMatrix r b).map (Polynomial.eval 0) =
      Matrix.of fun u v => if u.1 = v.1 ∧ (u.2.val : ℤ) - v.2.val = u.1.val
        then b u.2 v.2 else 0 := by
  ext u v
  by_cases h : u.1 = v.1 <;>
    simp [gaugeMatrix, h, gaugePolynomial_eval_zero]

theorem gaugeMatrix_conjugation (r : ℕ) (b : Matrix (Fin B) (Fin B) K)
    (x : K) (hx : x ≠ 0) (j : ℤ) :
    (gaugeMatrix r b).map (Polynomial.eval x) =
      Matrix.diagonal (gaugeWeight x j) *
        Matrix.kronecker (1 : Matrix (Fin r) (Fin r) K)
          (Matrix.of fun y' y : Fin B =>
            x ^ (((y'.val : ℤ) - y.val)^2 : ℤ) * b y' y) *
      Matrix.diagonal (fun u => (gaugeWeight x (j-1) u)⁻¹) := by
  ext u v
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : u.1 = v.1
  · simp only [gaugeMatrix, Matrix.map_apply, Matrix.of_apply, h, ite_true,
      Matrix.kronecker, Matrix.kroneckerMap, Matrix.one_apply, one_mul, gaugeWeight]
    exact gaugePolynomial_eval_ne_zero x hx v.1.val v.2.val u.2.val j (b u.2 v.2)
  · simp [gaugeMatrix, Matrix.kronecker, Matrix.kroneckerMap, Matrix.one_apply, h]

end Q484.Spectral
