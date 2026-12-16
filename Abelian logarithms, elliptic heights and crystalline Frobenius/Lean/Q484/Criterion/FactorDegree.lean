import Mathlib

namespace Q484.Criterion
open MvPolynomial

variable {F I V : Type*} [Field F] [Fintype I]
  (raw : Matrix I I (MvPolynomial V F)) (corr : Matrix I I F)

/-- Right multiplication by a constant matrix preserves each row degree bound. -/
theorem factorDegreeRow {d : ℕ} (i j : I)
    (hd : ∀ k, (raw i k).totalDegree ≤ d) :
    ((raw * corr.map C : Matrix I I (MvPolynomial V F)) i j).totalDegree ≤ d := by
  rw [Matrix.mul_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro k _
  refine (totalDegree_mul _ _).trans ?_
  rw [Matrix.map_apply, totalDegree_C, Nat.add_zero]
  exact hd k

theorem factorDegree {d : ℕ} (hd : ∀ i j, (raw i j).totalDegree ≤ d) (i j : I) :
    ((raw * corr.map C : Matrix I I (MvPolynomial V F)) i j).totalDegree ≤ d :=
  factorDegreeRow raw corr i j (hd i)

theorem factorCoeff (b : V →₀ ℕ) :
    (raw * corr.map C : Matrix I I (MvPolynomial V F)).map (fun p => p.coeff b) =
      raw.map (fun p => p.coeff b) * corr := by
  ext i j
  have hm (q : MvPolynomial V F) (u : F) : (q * C u).coeff b = q.coeff b * u := by
    rw [mul_comm, coeff_C_mul, mul_comm]
  simp only [Matrix.mul_apply, Matrix.map_apply, MvPolynomial.coeff_sum, hm]

end Q484.Criterion
