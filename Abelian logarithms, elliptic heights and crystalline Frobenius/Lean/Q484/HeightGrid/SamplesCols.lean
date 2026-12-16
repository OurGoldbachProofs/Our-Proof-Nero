import Q484.Crystal.Frame

namespace Q484.Height
open Q484.Crystal Matrix
noncomputable section
variable {K I J : Type*} [Field K]

def samplePeriodAction (U : Matrix (Fin 2) (Fin 2) K) (x : Col I J → K) : Col I J → K
  | .scalar => U.det * x .scalar
  | .log i a => (U *ᵥ fun b => x (.log i b)) a
  | .center j => x (.center j)
  | .moving a b => (U *ᵥ fun c => x (.moving c b)) a
  | .fixed a b => (U *ᵥ fun c => x (.fixed c b)) a

def samplePeriodLinear (I J : Type*) (U : Matrix (Fin 2) (Fin 2) K) :
    (Col I J → K) →ₗ[K] (Col I J → K) where
  toFun := samplePeriodAction U
  map_add' := by
    intro x y
    funext t
    cases t <;> simp [samplePeriodAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mul_add] <;> ring
  map_smul' := by
    intro c x
    funext t
    cases t <;> simp [samplePeriodAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      smul_eq_mul] <;> ring

variable [Fintype (Col I J)] [DecidableEq (Col I J)]

def samplePeriodMatrix (I J : Type*) [Fintype (Col I J)] [DecidableEq (Col I J)]
    (U : Matrix (Fin 2) (Fin 2) K) : Matrix (Col I J) (Col I J) K :=
  (samplePeriodLinear I J U).toMatrix'

theorem samplePeriodMatrix_apply (U : Matrix (Fin 2) (Fin 2) K) (x : Col I J → K) :
    samplePeriodMatrix I J U *ᵥ x = samplePeriodAction U x := by
  rw [samplePeriodMatrix, LinearMap.toMatrix'_mulVec]
  rfl

theorem samplePeriodMatrix_rawFrame (U B : Matrix (Fin 2) (Fin 2) K)
    (z : MarkIndex I J → K) :
    samplePeriodMatrix I J U *ᵥ rawFrame 1 B z = rawFrame U B z := by
  rw [samplePeriodMatrix_apply]
  funext t
  cases t with
  | scalar => simp [samplePeriodAction, rawFrame]
  | center j => rfl
  | log i a => simp only [samplePeriodAction, rawFrame, one_mul, Matrix.mulVec_mulVec]
  | moving a b => simp [samplePeriodAction, rawFrame, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  | fixed a b =>
    change (U *ᵥ fun c => (1 : Matrix (Fin 2) (Fin 2) K) c b) a = U a b
    exact congrArg (fun V : Matrix (Fin 2) (Fin 2) K => V a b) (mul_one U)

theorem samplePeriodMatrix_one (I J : Type*) [Fintype (Col I J)] [DecidableEq (Col I J)] :
    samplePeriodMatrix I J (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [samplePeriodMatrix_apply, Matrix.one_mulVec]
  funext t
  cases t <;> simp only [samplePeriodAction, Matrix.one_mulVec, Matrix.det_one, one_mul]

theorem samplePeriodMatrix_mul (I J : Type*) [Fintype (Col I J)] [DecidableEq (Col I J)]
    (U V : Matrix (Fin 2) (Fin 2) K) :
    samplePeriodMatrix I J (U * V) = samplePeriodMatrix I J U * samplePeriodMatrix I J V := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, samplePeriodMatrix_apply, samplePeriodMatrix_apply,
    samplePeriodMatrix_apply]
  funext t
  cases t <;> simp only [samplePeriodAction, Matrix.det_mul, mul_assoc,
    Matrix.mulVec_mulVec]

theorem samplePeriodMatrix_isUnit (I J : Type*) [Fintype (Col I J)] [DecidableEq (Col I J)]
    (U : Matrix (Fin 2) (Fin 2) K) (hU : U.det ≠ 0) :
    IsUnit (samplePeriodMatrix I J U) := by
  refine ⟨⟨samplePeriodMatrix I J U, samplePeriodMatrix I J U⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← samplePeriodMatrix_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hU),
      samplePeriodMatrix_one]
  · rw [← samplePeriodMatrix_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hU),
      samplePeriodMatrix_one]

end
end Q484.Height


