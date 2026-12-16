import Q473Plus.Surface.InverseTranspose

namespace Q473Plus.Surface
open Matrix
variable (R : Type*) [CommRing R] (n : ℕ)

def blockDual : blockGSp R n ≃* blockGSp R n where
  toFun g := ⟨matrixInverseTranspose _ R g.val,(matrixInverseTranspose_mem_blockGSp g.val).mpr g.property⟩
  invFun g := ⟨matrixInverseTranspose _ R g.val,(matrixInverseTranspose_mem_blockGSp g.val).mpr g.property⟩
  left_inv g := Subtype.ext (matrixInverseTranspose_involutive _ R g.val)
  right_inv g := Subtype.ext (matrixInverseTranspose_involutive _ R g.val)
  map_mul' g h := Subtype.ext (map_mul (matrixInverseTranspose _ R) g.val h.val)

theorem blockDual_continuous [TopologicalSpace R] : Continuous (blockDual R n) :=
  by
    have h : Continuous (fun g : blockGSp R n => matrixInverseTranspose _ R g.val) :=
      (matrixInverseTranspose_continuous (Fin n ⊕ Fin n) R).comp continuous_subtype_val
    exact h.subtype_mk _

theorem blockDual_involutive : Function.Involutive (blockDual R n) :=
  fun g => Subtype.ext (matrixInverseTranspose_involutive _ R g.val)

theorem blockDual_action (g : blockGSp R n) (v : Fin n ⊕ Fin n → R) :
    (blockDual R n g).val.valᵀ *ᵥ v = (g.val⁻¹).val *ᵥ v := by
  change ((g.val⁻¹).valᵀ)ᵀ *ᵥ v = _
  rw [transpose_transpose]

end Q473Plus.Surface


