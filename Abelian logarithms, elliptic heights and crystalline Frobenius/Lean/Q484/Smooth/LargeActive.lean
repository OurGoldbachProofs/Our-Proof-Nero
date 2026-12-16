import Q484.Compression.ConditionedStation
import Q484.Smooth.TensorShift

namespace Q484.Smooth

open Q484.Compression Matrix

variable {Y F : Type*} [Fintype Y] [DecidableEq Y] [Fintype F] [DecidableEq F]
    {R : Type*} [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

set_option maxHeartbeats 1000000 in
theorem largeActive_rank (f : (R → Fin N) ↪ F) (A : Matrix Y F ℂ) (D : Matrix F Y ℂ)
    (hDA : D * A = 1) (E : Matrix Y Y ℂ) (u : R → ℤ) :
    (E - A.submatrix id f * tensorCyclicShift N u * D.submatrix f id).rank ≤
      (E * A.submatrix id f - A.submatrix id f * tensorCyclicShift N u).rank +
        (Fintype.card Y - Fintype.card (R → Fin N)) := by
  let X := A.submatrix id f
  let P := D.submatrix f id
  let B := E - X * tensorCyclicShift N u * P
  let C := E * X - X * tensorCyclicShift N u
  have hp : P * X = 1 := conditionedColumns f A D hDA
  have hb : B * X = C := by
    unfold B C
    rw [Matrix.sub_mul, Matrix.mul_assoc (X * tensorCyclicShift N u), hp, Matrix.mul_one]
  let g : LinearMap.ker C.mulVecLin →ₗ[ℂ] LinearMap.ker B.mulVecLin :=
    (X.mulVecLin.comp (LinearMap.ker C.mulVecLin).subtype).codRestrict
      (LinearMap.ker B.mulVecLin) (by
        intro v
        rw [LinearMap.mem_ker]
        change B *ᵥ (X *ᵥ v.val) = 0
        rw [Matrix.mulVec_mulVec, hb]
        exact v.property)
  have hg : Function.Injective g := by
    intro v w h
    have h' : P *ᵥ (X *ᵥ v.val) = P *ᵥ (X *ᵥ w.val) :=
      congrArg (fun z : LinearMap.ker B.mulVecLin => P *ᵥ z.val) h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hp, Matrix.one_mulVec,
      Matrix.one_mulVec] at h'
    exact Subtype.ext h'
  have hdim := LinearMap.finrank_le_finrank_of_injective hg
  have hB := B.mulVecLin.finrank_range_add_finrank_ker
  have hC := C.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hB
  rw [Module.finrank_pi] at hC
  change Module.finrank ℂ (LinearMap.range B.mulVecLin) ≤
    Module.finrank ℂ (LinearMap.range C.mulVecLin) + (Fintype.card Y - Fintype.card (R → Fin N))
  omega

end Q484.Smooth

