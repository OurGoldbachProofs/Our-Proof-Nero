import Mathlib

namespace Q484.Height

/-- No topology on the source is needed. The quotient of the source
embeds into the finite quotient of the compact target. -/
theorem bernardi_comap_finiteIndex {G E : Type*} [AddCommGroup G] [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [CompactSpace E]
    (f : G →+ E) (U : AddSubgroup E) (hU : IsOpen (U : Set E)) :
    (U.comap f).FiniteIndex := by
  letI : Finite (E ⧸ U) := U.quotient_finite_of_isOpen hU
  let φ := (QuotientAddGroup.mk' U).comp f
  have hker : φ.ker = U.comap f := by
    ext x
    change (QuotientAddGroup.mk' U) (f x) = 0 ↔ f x ∈ U
    exact QuotientAddGroup.eq_zero_iff _
  rw [← hker, AddSubgroup.finiteIndex_iff_finite_quotient]
  exact Finite.of_injective _ (QuotientAddGroup.quotientKerEquivRange φ).injective

end Q484.Height
