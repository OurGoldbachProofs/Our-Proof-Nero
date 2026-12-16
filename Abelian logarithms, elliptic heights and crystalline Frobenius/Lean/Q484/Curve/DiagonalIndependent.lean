import Mathlib

namespace Q484.Curve
open Module
variable {F R K : Type*} [Field F] [CommRing R] [Field K] [Algebra F R]
    [Algebra F K] [Algebra R K] [IsScalarTower F R K] [IsDomain R] [IsFractionRing R K]
    {g : ℕ} {ι : Type*} [Fintype ι]

/-- If the sum of the translated tangent lines at a tuple of points is
surjective, then the coefficients of the invariant differentials on the
curve are linearly independent over the constants. -/
theorem diagonalIndependent (v : Fin g → R) (x : ι → R →ₐ[F] F)
    (h : Function.Surjective (fun t : ι → F => fun j => ∑ i, t i * x i (v j))) :
    LinearIndependent F (fun j => algebraMap R K (v j)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have hr : ∑ k, c k • v k = 0 := by
    apply IsFractionRing.injective R K
    rw [map_sum,map_zero]
    simpa only [Algebra.smul_def,
      map_mul,← IsScalarTower.algebraMap_apply F R K] using hc
  have he (i : ι) : ∑ k, c k * x i (v k) = 0 := by
    simpa [map_sum] using congrArg (x i) hr
  obtain ⟨t,ht⟩ := h (Pi.single j 1)
  calc
    c j = ∑ k, c k * (Pi.single j (1 : F) : Fin g → F) k := by
      simp [Pi.single_apply]
    _ = ∑ k, c k * ∑ i, t i * x i (v k) := by rw [← ht]
    _ = ∑ i, t i * ∑ k, c k * x i (v k) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 0 := by simp [he]

end Q484.Curve
