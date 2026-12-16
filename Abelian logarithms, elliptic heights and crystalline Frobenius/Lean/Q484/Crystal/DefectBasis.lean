import Mathlib

namespace Q484.Crystal

variable {K F : Type} [Field K] [Field F] [Algebra F K]

/-- Test the intertwining identity on the two coordinate vectors. -/
theorem defect_basis (A : (Matrix (Fin 2) (Fin 2) F)ˣ)
    (X Y : Matrix (Fin 2) (Fin 2) K)
    (h : ∀ v : Fin 2 → K,
      ((algebraMap F K).mapMatrix A.val).mulVec (X.mulVec v) =
      Y.mulVec (((algebraMap F K).mapMatrix A.val).mulVec v)) :
    (algebraMap F K).mapMatrix A.val * X = Y * (algebraMap F K).mapMatrix A.val := by
  ext i j
  have hc := h (Pi.single j 1)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one] at hc
  exact congrFun hc i

/-- A ring endomorphism fixes the standard basis, so no surjectivity is needed. -/
theorem defect_basis_semilinear (A : (Matrix (Fin 2) (Fin 2) F)ˣ)
    (X Y : Matrix (Fin 2) (Fin 2) K) (σ : K →+* K)
    (h : ∀ v : Fin 2 → K,
      ((algebraMap F K).mapMatrix A.val).mulVec (fun i => σ (X.mulVec v i)) =
      Y.mulVec (((algebraMap F K).mapMatrix A.val).mulVec (fun i => σ (v i)))) :
    (algebraMap F K).mapMatrix A.val * X.map σ = Y * (algebraMap F K).mapMatrix A.val := by
  ext i j
  have hc := h (Pi.single j 1)
  have he : (fun r => σ ((Pi.single j 1 : Fin 2 → K) r)) = Pi.single j 1 := by
    funext r
    by_cases hr : r = j <;> simp [Pi.single_apply, hr]
  rw [he, Matrix.mulVec_single_one, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hc
  exact congrFun hc i

end Q484.Crystal

