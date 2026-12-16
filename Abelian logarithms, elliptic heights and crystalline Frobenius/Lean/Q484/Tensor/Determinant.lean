import Mathlib

namespace Q484.Tensor

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {k : ℕ}

/-- Ordered tensor coordinates, with the output multi-index on the left. -/
def sampleAction (A : Matrix ι ι K) (H : (Fin k → ι) → K)
    (i : Fin k → ι) : K :=
  ∑ j : Fin k → ι, (∏ s, A (i s) (j s)) * H j

theorem sampleAction_smul (c : K) (A : Matrix ι ι K)
    (H : (Fin k → ι) → K) (i : Fin k → ι) :
    sampleAction (c • A) H i = c^k * sampleAction A H i := by
  unfold sampleAction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Matrix.smul_apply, Finset.prod_mul_distrib, mul_assoc]

theorem sampleAction_mul (A B : Matrix ι ι K)
    (H : (Fin k → ι) → K) (i : Fin k → ι) :
    sampleAction (A * B) H i = sampleAction A (sampleAction B H) i := by
  unfold sampleAction
  simp only [Matrix.mul_apply, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_mul_distrib, mul_assoc]

/-- Equation (sampledir), for an arbitrary tensor evaluated at a node.
The relabelling g acts on the output, so its product with the adjugate
has g on the left. -/
theorem sampleDirection_det (τ : K) (M g : Matrix ι ι K) (hm : M.det ≠ 0)
    (H : (Fin k → ι) → K) (i : Fin k → ι) :
    M.det^k * sampleAction g (sampleAction (τ • M⁻¹) H) i =
      τ^k * sampleAction (g * M.adjugate) H i := by
  have ha : M.det • M⁻¹ = M.adjugate := by
    calc
      _ = (M.det • (1 : Matrix ι ι K)) * M⁻¹ := by rw [Matrix.smul_mul, one_mul]
      _ = M.adjugate := by
        rw [← Matrix.adjugate_mul, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm),
          mul_one]
  rw [← sampleAction_mul, Matrix.mul_smul, sampleAction_smul,
    mul_left_comm, ← sampleAction_smul, ← Matrix.mul_smul, ha]

theorem sampleDirection_coordinate (τ : K) (M : Matrix ι ι K) (hm : M.det ≠ 0)
    (H : (Fin k → ι) → K) (i : Fin k → ι) :
    sampleAction (τ • M⁻¹) H i =
      (τ^k * ∑ j : Fin k → ι, (∏ s, M.adjugate (i s) (j s)) * H j) / M.det^k := by
  have e := sampleDirection_det τ M 1 hm H i
  rw [← sampleAction_mul, one_mul, one_mul] at e
  rw [eq_div_iff (pow_ne_zero _ hm), mul_comm]
  exact e

end Q484.Tensor
