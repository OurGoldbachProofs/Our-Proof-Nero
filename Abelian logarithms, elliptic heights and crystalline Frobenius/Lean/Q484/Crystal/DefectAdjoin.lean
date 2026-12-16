import Mathlib

namespace Q484.Crystal

variable {K : Type} [Field K] [CharZero K] (σ : K ≃ₐ[ℚ] K)

theorem defect_closure_stable {x : K} :
    σ x ∈ algebraicClosure ℚ K ↔ x ∈ algebraicClosure ℚ K :=
  map_mem_algebraicClosure_iff σ.toAlgHom

theorem defect_adjoin_map (S : Set K) (B : IntermediateField (algebraicClosure ℚ K) K)
    (h : ∀ x : K, x ∈ S → σ x ∈ B) :
    ∀ x : K, x ∈ IntermediateField.adjoin (algebraicClosure ℚ K) S → σ x ∈ B := by
  let U := B.toSubfield.comap σ.toAlgHom.toRingHom
  have inc : ∀ a : algebraicClosure ℚ K, algebraMap (algebraicClosure ℚ K) K a ∈ U := by
    intro a
    change σ a.val ∈ B
    exact B.algebraMap_mem ⟨σ a.val, (defect_closure_stable σ).mpr a.property⟩
  have le : IntermediateField.adjoin (algebraicClosure ℚ K) S ≤ U.toIntermediateField inc :=
    IntermediateField.adjoin_le_iff.mpr (fun x hx => h x hx)
  exact fun _ hx => le hx

end Q484.Crystal
