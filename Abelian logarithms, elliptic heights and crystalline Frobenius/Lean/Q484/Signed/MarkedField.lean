import Q484.Signed.SecondField
import Q484.Signed.Recovery

namespace Q484.Signed

/- §8, lines 3696–3706. K here is the field of marked periods. -/
theorem regulators_over_marks {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a b t A B x y : L}
    (ha : a ∈ (⊥ : IntermediateField K L)) (hb : b ∈ (⊥ : IntermediateField K L))
    (ht : t ∈ (⊥ : IntermediateField K L)) (hx : x ∈ (⊥ : IntermediateField K L))
    (hy : y ∈ (⊥ : IntermediateField K L)) (ht0 : t ≠ 0) (hb0 : b ≠ 0)
    (hB : B ≠ 0) (hxy : x ≠ y)
    (hi : AlgebraicIndependent K (fun i : Bool => if i then B else A)) :
    AlgebraicIndependent K (fun i : Bool =>
      if i then regulatorValue a b t A B y else regulatorValue a b t A B x) := by
  apply second_field_independent hi
  have he : Set.range (fun i : Bool =>
      if i then regulatorValue a b t A B y else regulatorValue a b t A B x) =
      {regulatorValue a b t A B x, regulatorValue a b t A B y} := by
    ext v
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  intro i
  rw [he, signed_field_eq ha hb ht hx hy ht0 hb0 hB hxy]
  apply IntermediateField.subset_adjoin
  cases i <;> simp

end Q484.Signed
