import Mathlib

namespace Q484.Geometry

variable {ρ K : Type*} [DecidableEq ρ] [Fintype ρ] [Field K] [CharZero K]

/-- Columns of the differential in the given rational coordinates. -/
def rationalMatrix (T : (ρ → ℚ) →ₗ[ℚ] (ρ → ℚ)) : Matrix ρ ρ ℚ :=
  Matrix.of fun r s => T (fun i => if s = i then 1 else 0) r

private theorem action_columns {F : Type*} [Field F]
    (T : (ρ → F) →ₗ[F] (ρ → F)) (v : ρ → F) (r : ρ) :
    T v r = ∑ s, T (fun i => if s = i then 1 else 0) r * v s := by
  have hv : v = ∑ s, v s • (fun i => if s = i then (1 : F) else 0) := by
    funext i
    rw [Finset.sum_apply]
    simp [Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem rationalMatrix_apply (T : (ρ → ℚ) →ₗ[ℚ] (ρ → ℚ)) (v : ρ → ℚ) (r : ρ) :
    T v r = ∑ s, rationalMatrix T r s * v s :=
  action_columns T v r

/-- A scalar extension is determined by its restriction to rational vectors. -/
theorem extendedMatrix_apply (T : (ρ → ℚ) →ₗ[ℚ] (ρ → ℚ))
    (S : (ρ → K) →ₗ[K] (ρ → K))
    (h : ∀ v : ρ → ℚ, S (fun i => algebraMap ℚ K (v i)) =
      fun i => algebraMap ℚ K (T v i)) (v : ρ → K) (r : ρ) :
    S v r = ∑ s, algebraMap ℚ K (rationalMatrix T r s) * v s := by
  rw [action_columns S v r]
  refine Finset.sum_congr rfl ?_
  intro s _
  apply congrArg (fun z : K => z * v s)
  simpa [rationalMatrix, apply_ite] using
    congrFun (h (fun i => if s = i then 1 else 0)) r

/-- §11, line 4168. Apply functoriality of logarithms and the scalar
extension property to obtain hL in Rank.rank_of_joint_independence. -/
theorem log_matrix_action {D M : Type*} [SMul D M] [AddCommGroup M] [Module ℚ M]
    (T : D → (ρ → ℚ) →ₗ[ℚ] (ρ → ℚ))
    (S : D → (ρ → K) →ₗ[K] (ρ → K))
    (h : ∀ d (v : ρ → ℚ), S d (fun i => algebraMap ℚ K (v i)) =
      fun i => algebraMap ℚ K (T d v i))
    (L : M →ₗ[ℚ] (ρ → K)) (hfun : ∀ (d : D) (v : M), L (d • v) = S d (L v)) :
    ∀ (d : D) (v : M) (r : ρ),
      L (d • v) r = ∑ s, algebraMap ℚ K (rationalMatrix (T d) r s) * L v s := by
  intro d v r
  rw [hfun]
  exact extendedMatrix_apply (T d) (S d) (h d) (L v) r

end Q484.Geometry
