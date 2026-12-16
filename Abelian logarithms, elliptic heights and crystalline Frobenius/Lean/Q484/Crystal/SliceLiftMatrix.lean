import Q484.Crystal.SliceMatrix
import Q484.Crystal.SliceCorrection

namespace Q484.Crystal
open Matrix IsLocalRing

theorem slice_lift_matrix {A : Type*} [CommRing A] [IsLocalRing A]
    (W T : WeierstrassCurve A) (l : Fin 5)
    (he : W.map (residue A) = T.map (residue A))
    (ht : ∀ w : Fin 4 → ResidueField A,
      (∀ i : Fin 5, i ≠ l → sliceTangent (T.map (residue A)) w i = 0) → w = 0) :
    ∃ L : (Fin 5 → A) ≃ₗ[A] (Fin 5 → A),
      ∀ v, L v = (sliceMatrix W T l).mulVec v := by
  have hi : Function.Injective ((sliceMatrix W T l).map (residue A)).mulVec := by
    rw [sliceMatrix_map, he]
    exact sliceMatrix_injective _ _ ht
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (slice_matrix_unit _ hi)
  let M := sliceMatrix W T l
  let L : (Fin 5 → A) ≃ₗ[A] (Fin 5 → A) :=
    { toFun := M.mulVec
      invFun := (M⁻¹).mulVec
      map_add' := fun x y => Matrix.mulVec_add M x y
      map_smul' := fun a x => Matrix.mulVec_smul M a x
      left_inv := fun x => by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec]
      right_inv := fun x => by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu, Matrix.one_mulVec] }
  exact ⟨L,fun _ => rfl⟩

end Q484.Crystal

