import Mathlib

noncomputable section
namespace Q484.Arch

/- Section 3.1, line 868. Use the Euclidean metric on monomial coefficients. -/
theorem jetMatrix_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j, ‖A i j‖ ≤ B) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) A‖ ≤ Fintype.card ι * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  have row (i : ι) :
      ‖A.mulVec x.ofLp i‖ ^ 2 ≤ (Fintype.card ι * B ^ 2) * ‖x‖ ^ 2 := by
    have ht : ‖A.mulVec x.ofLp i‖ ≤ ∑ j, B * ‖x.ofLp j‖ := by
      unfold Matrix.mulVec dotProduct
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
    rw [EuclideanSpace.norm_sq_eq x]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => B) (fun j => ‖x.ofLp j‖)
  have hs : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) A x‖ ^ 2 ≤
      ((Fintype.card ι : ℝ) * B * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  exact le_of_sq_le_sq hs (by positivity)

variable {d : ℕ}

/-- Taking S to consist of the multiindices of total degree below J gives
    multiplication modulo the J-th power of the maximal ideal. -/
def jetMulMatrix (S : Finset (Fin d → ℕ)) (a : (Fin d → ℕ) → ℂ) :
    Matrix (↥S) (↥S) ℂ :=
  Matrix.of fun i j => if j.val ≤ i.val then a (i.val - j.val) else 0

theorem jetMul_opNorm_le (S : Finset (Fin d → ℕ)) (a : (Fin d → ℕ) → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ i ∈ S, ∀ j ≤ i, ‖a j‖ ≤ B) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S a)‖ ≤ S.card * B := by
  rw [← Fintype.card_coe S]
  apply jetMatrix_opNorm_le _ hB
  intro i j
  simp only [jetMulMatrix, Matrix.of_apply]
  split
  · exact ha i.val i.property _ (fun k => Nat.sub_le _ _)
  · simpa using hB

theorem jetMul_opNorm_error (S : Finset (Fin d → ℕ)) (a b : (Fin d → ℕ) → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hab : ∀ i ∈ S, ∀ j ≤ i, ‖a j - b j‖ ≤ B) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S a) - Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S b)‖ ≤
      S.card * B := by
  have he : jetMulMatrix S a - jetMulMatrix S b = jetMulMatrix S (a - b) := by
    ext i j
    simp only [Matrix.sub_apply, jetMulMatrix, Matrix.of_apply, Pi.sub_apply]
    split <;> simp
  rw [← map_sub, he]
  exact jetMul_opNorm_le S (a - b) hB hab

end Q484.Arch
