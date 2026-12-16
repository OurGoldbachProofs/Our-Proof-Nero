import Q484.AddChange.Cost

namespace Q484.AddChange

theorem affine_scale_le {J F : Type*} [Fintype J] [Field F] [NumberField F]
    (z : Option J → F) (hz : z none ≠ 0) :
    affineHeight (fun j => z (some j) / z none) ≤ affineHeight z := by
  have he : (fun i : Option J => i.elim 1 (fun j => z (some j) / z none)) =
      (z none)⁻¹ • z := by
    funext i
    cases i with
    | none => exact (inv_mul_cancel₀ hz).symm
    | some j => exact div_eq_inv_mul _ _
  unfold affineHeight
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [he, Height.logHeight_smul_eq_logHeight z (inv_ne_zero hz)]
  exact Height.logHeight_comp_le (some : Option J → Option (Option J))
    (fun i : Option (Option J) => i.elim 1 z)

end Q484.AddChange
