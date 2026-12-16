import Mathlib

namespace Q484.Crystal
open Module
variable {F K M N : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- L transports the reference fibre to the moving fibre.
The comparison used for the marked coordinates transports in the reverse direction. -/
theorem frame_direction (r : Basis (Fin 2) K M) (s : Basis (Fin 2) K N)
    (e : M ≃ₗ[K] N) (a : M →ₗ[K] M) (t : N →ₗ[K] N)
    (comm : ∀ x, t (e x) = e (a x))
    (A : Matrix (Fin 2) (Fin 2) F)
    (ha : LinearMap.toMatrix r r a = A.map (algebraMap F K))
    (hvol : (LinearMap.toMatrix r s e.toLinearMap).det = 1) :
    let L := LinearMap.toMatrix r s e.toLinearMap
    let B := LinearMap.toMatrix s r e.symm.toLinearMap
    B = L⁻¹ ∧ B.det = 1 ∧
      LinearMap.toMatrix s s t = B⁻¹ * A.map (algebraMap F K) * B := by
  intro L B
  have h : L * B = 1 := by
    unfold L B
    rw [← LinearMap.toMatrix_comp]
    have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => e.apply_symm_apply x
    rw [he,LinearMap.toMatrix_id]
  have hb : B.det = 1 := by
    have hd := congrArg Matrix.det h
    rw [Matrix.det_mul,show L.det = 1 from hvol,one_mul,Matrix.det_one] at hd
    exact hd
  have bi : B = L⁻¹ := by
    have hu : IsUnit L.det := by rw [show L.det = 1 from hvol]; exact isUnit_one
    calc
      B = L⁻¹ * L * B := by rw [Matrix.nonsing_inv_mul L hu,one_mul]
      _ = L⁻¹ := by rw [mul_assoc,h,mul_one]
  have li : B⁻¹ = L := by
    have hu : IsUnit B.det := by rw [hb]; exact isUnit_one
    calc
      B⁻¹ = L * B * B⁻¹ := by rw [h,one_mul]
      _ = L := by rw [mul_assoc,Matrix.mul_nonsing_inv B hu,mul_one]
  refine ⟨bi,hb,?_⟩
  rw [li,← ha]
  unfold L B
  rw [← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp]
  apply congrArg (LinearMap.toMatrix s s)
  ext x
  exact (congrArg t (e.apply_symm_apply x)).symm.trans (comm (e.symm x))

end Q484.Crystal
