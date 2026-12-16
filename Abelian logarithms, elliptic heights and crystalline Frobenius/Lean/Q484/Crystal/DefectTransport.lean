import Q484.Crystal.DefectSubadd

namespace Q484.Crystal
open Cardinal Module
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [CharZero K]

/-- Restrict scalars to the rationals before transporting the subfield.
The automorphism can act nontrivially on the algebraic constants. -/
theorem defect_transport_le (σ : K ≃ₐ[ℚ] K)
    (A B : IntermediateField (algebraicClosure ℚ K) K)
    (h : ∀ x : K, x ∈ A → σ x ∈ B) :
    Algebra.trdeg (algebraicClosure ℚ K) A ≤ Algebra.trdeg (algebraicClosure ℚ K) B := by
  let f : A →ₐ[ℚ] K := σ.toAlgHom.comp (A.val.restrictScalars ℚ)
  let g : A →ₐ[ℚ] B := f.codRestrict (B.restrictScalars ℚ).toSubalgebra
    (fun x => h x x.property)
  have ht : Algebra.trdeg ℚ A ≤ Algebra.trdeg ℚ B := trdeg_le_of_injective g g.injective
  have hz : Algebra.trdeg ℚ (algebraicClosure ℚ K) = 0 :=
    trdeg_eq_zero (R := ℚ) (A := ↥(algebraicClosure ℚ K))
  rw [defect_trdeg_add ℚ (algebraicClosure ℚ K) A,
      defect_trdeg_add ℚ (algebraicClosure ℚ K) B, hz, zero_add, zero_add] at ht
  exact ht

end Q484.Crystal
