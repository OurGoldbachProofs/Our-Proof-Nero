import Mathlib

namespace Q484.Division

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- Section 2. A division action trivial over a finite intermediate field
has an open kernel. Its fixed field recovers the kernel exactly. -/
theorem fixedField_of_contains (H : Subgroup (Ω ≃ₐ[K] Ω)) [H.Normal]
    (E : IntermediateField K Ω) [FiniteDimensional K E] (h : E.fixingSubgroup ≤ H) :
    FiniteDimensional K (IntermediateField.fixedField H) ∧
    Normal K (IntermediateField.fixedField H) ∧
    (IntermediateField.fixedField H).fixingSubgroup = H := by
  have ho := Subgroup.isOpen_mono h (IntermediateField.fixingSubgroup_isOpen E)
  have he : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField
      (⟨H, H.isClosed_of_isOpen ho⟩ : ClosedSubgroup (Ω ≃ₐ[K] Ω))
  have hg : FiniteDimensional K (IntermediateField.fixedField H) ∧
      IsGalois K (IntermediateField.fixedField H) := by
    apply (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois _).mp
    rw [he]
    exact ⟨ho, inferInstance⟩
  letI := hg.2
  exact ⟨hg.1, inferInstance, he⟩

end Q484.Division
