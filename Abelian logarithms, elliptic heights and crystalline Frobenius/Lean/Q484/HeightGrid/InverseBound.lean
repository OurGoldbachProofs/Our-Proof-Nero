import Q484.HeightGrid.ArchNodes
import Q484.Readout.TensorNorm

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix
noncomputable section
variable {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
  (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
  (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))

include hU in
theorem inverse_shear (z : MarkParam I J → ℂ) :
    U.det⁻¹ • (markedIncrementMatrix row col z n hn Ω U hτ)⁻¹ =
      (shearMatrix row col z).adjugate * (samplePeriodMatrix I J U)⁻¹ := by
  let M := markedIncrementMatrix row col z n hn Ω U hτ
  let P := samplePeriodMatrix I J U
  let A := shearMatrix row col z
  have hm : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (markedIncrementMatrix_unit row col z n hn Ω U hτ)
  have eq : U.det • M = P * A := markedIncrementMatrix_eq row col z n hn Ω U hτ hU
  have hp : IsUnit P.det := by
    have h : IsUnit (U.det • M).det := by
      rw [Matrix.det_smul]
      exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hτ)).mul hm
    rw [eq, Matrix.det_mul, show A.det = 1 from shear_det row col z, mul_one] at h
    exact h
  have left : (U.det⁻¹ • M⁻¹) * (P * A) = 1 := by
    rw [← eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hτ, one_smul,
      Matrix.nonsing_inv_mul M hm]
  have right : P * A * (A.adjugate * P⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc P A A.adjugate, Matrix.mul_adjugate,
      show A.det = 1 from shear_det row col z, one_smul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hp]
  change U.det⁻¹ • M⁻¹ = A.adjugate * P⁻¹
  calc
    _ = (U.det⁻¹ • M⁻¹) * (P * A * (A.adjugate * P⁻¹)) := by rw [right, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, left, Matrix.one_mul]

include hU in
theorem inverse_node_bound (r L : ℕ) (a : MarkIndex I J → ℤ) (x : MarkParam I J → Fin L)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ i j, ∑ k, nodeMass (Algebra.ofId ℚ ℂ) L ((shearPoly row col).adjugate i k) *
      ‖(samplePeriodMatrix I J U)⁻¹ k j‖ ≤ B) :
    ‖tensorAction (2*r)
      (U.det⁻¹ • (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)⁻¹)‖ ≤
      (Fintype.card (Col I J) : ℝ)^(2*r) * B^(2*r) := by
  rw [inverse_shear row col n hn Ω U hτ hU]
  refine norm_tensorAction_le _ _ B hB ?_
  intro i j
  let z := fullPoint a (some x)
  have hadj : (shearPoly row col).adjugate.map (aeval z) = (shearMatrix row col z).adjugate := by
    exact ((aeval z : MvPolynomial (MarkParam I J) ℚ →ₐ[ℚ] ℂ).map_adjugate
      (shearPoly row col)).trans (congrArg Matrix.adjugate (shearPoly_eval row col z))
  have he : (Algebra.ofId ℚ ℂ).comp (aeval (fun i => gridNode ℚ (x i))) = aeval z := by
    ext i
    simp [z, fullPoint, gridPoint, gridNode]
  rw [← hadj, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (hb i j))
  intro k _
  rw [norm_mul, Matrix.map_apply, ← he]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa only [AlgHom.comp_apply, aeval_eq_eval] using
    nodeMass_bound (Algebra.ofId ℚ ℂ) L ((shearPoly row col).adjugate i k) x

end
end Q484.HeightGrid

