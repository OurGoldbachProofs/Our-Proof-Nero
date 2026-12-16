import Q484.Signed.CMBaseClosure
import Q484.Geometry.NumberLocal

namespace Q484.Signed
open Q484.Geometry

variable {F K : Type} [Field F] [NumberField F] [NontriviallyNormedField K]
  [CharZero K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (σ : F →ₐ[ℚ] K)

theorem cmBaseClosure_finite : FiniteDimensional ℚ_[p] ↥(cmBaseClosure p σ) := by
  letI := σ.toRingHom.toAlgebra
  have he : cmBaseClosure p σ = numberLocal p F K := by
    apply le_antisymm
    · have hc : IsClosed (numberLocal p F K : Set K) := by
        letI : FiniteDimensional ℚ_[p] ↥(numberLocal p F K).toSubalgebra.toSubmodule :=
          numberLocal_finiteDimensional p F K
        exact (numberLocal p F K).toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
      change (cmBaseClosure p σ : Set K) ⊆ (numberLocal p F K : Set K)
      rw [cmBaseClosure_carrier]
      apply closure_minimal _ hc
      rintro _ ⟨x,rfl⟩
      exact numberLocal_mem p F K x
    · unfold numberLocal
      apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      exact (cmBasePoint p σ (Field.exists_primitive_element ℚ F).choose).property
  rw [he]
  exact numberLocal_finiteDimensional p F K

end Q484.Signed
