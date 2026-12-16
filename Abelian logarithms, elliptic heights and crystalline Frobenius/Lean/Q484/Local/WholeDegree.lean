import Mathlib

namespace Q484.Local
open MvPolynomial
variable {F K I V : Type*} [Field F] [Field K] [Fintype I] {degree : ℕ}

/-- A constant right correction and a constant lift preserve the entrywise
degree bound independently of the sizes of their coefficients. -/
theorem wholeDegree (shift : Matrix I I (MvPolynomial V F)) (corr lift : Matrix I I F)
    (hd : ∀ i j, (shift i j).totalDegree ≤ degree) (i j : I) :
    ((shift * corr.map C + lift.map C : Matrix I I (MvPolynomial V F)) i j).totalDegree ≤ degree := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  exact hd i k

/-- This form directly consumes the mapped shift bound returned by wholeWave. -/
theorem wholeDegree_map (φ : F →+* K) (shift : Matrix I I (MvPolynomial V F))
    (corr lift : Matrix I I F)
    (hd : ∀ i j, (MvPolynomial.map φ (shift i j)).totalDegree ≤ degree) (i j : I) :
    (MvPolynomial.map φ ((shift * corr.map C + lift.map C :
      Matrix I I (MvPolynomial V F)) i j)).totalDegree ≤ degree := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, map_add, map_sum,
    map_mul, MvPolynomial.map_C]
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  exact hd i k

end Q484.Local
