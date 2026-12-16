import Mathlib

namespace Q473Plus.Volume

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In logarithmic coordinates the monomial with exponent matrix A acts
on tangent coordinates by multiplication by A. On an ordered tuple of
tangent vectors, stored as rows, this is right multiplication by Aᵀ. -/
theorem log_top_pullback (A : Matrix ι ι ℤ) :
    Matrix.detRowAlternating.compLinearMap
      (A.map (fun z => (z : ℂ))).mulVecLin =
      (A.det : ℂ) • (Matrix.detRowAlternating : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ) := by
  refine AlternatingMap.ext fun v => ?_
  let B : Matrix ι ι ℂ := Matrix.of v
  let C : Matrix ι ι ℂ := A.map (fun z => (z : ℂ))
  have rows : (fun i => C.mulVecLin (v i)) = (B * C.transpose : Matrix ι ι ℂ) := by
    funext i j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [AlternatingMap.compLinearMap_apply]
  change Matrix.detRowAlternating (fun i => C.mulVecLin (v i)) = _
  rw [rows]
  change (B * C.transpose).det = (A.det : ℂ) * B.det
  rw [Matrix.det_mul, Matrix.det_transpose, Int.cast_det, mul_comm]

theorem log_top_multiplier_ne_zero (A : Matrix ι ι ℤ) (h : A.det ≠ 0) :
    (A.det : ℂ) ≠ 0 := by
  exact_mod_cast h

theorem log_top_pullback_ne_zero (A : Matrix ι ι ℤ) (h : A.det ≠ 0) :
    Matrix.detRowAlternating.compLinearMap
      (A.map (fun z => (z : ℂ))).mulVecLin ≠ 0 := by
  rw [log_top_pullback]
  intro hz
  have he := congrArg (fun f : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ => f (1 : Matrix ι ι ℂ)) hz
  change (A.det : ℂ) * (1 : Matrix ι ι ℂ).det = 0 at he
  rw [Matrix.det_one, mul_one] at he
  exact log_top_multiplier_ne_zero A h he

end Q473Plus.Volume
