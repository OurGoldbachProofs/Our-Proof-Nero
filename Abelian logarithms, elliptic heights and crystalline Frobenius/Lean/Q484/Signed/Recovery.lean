import Mathlib

/-! §8, lines 3696–3706. Recover the Frobenius entries over the marked field.
The statement uses an arbitrary intermediate field so that it applies also
when the ambient field is not algebraic over the field of marked values. -/

namespace Q484.Signed

section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def regulatorValue (a b t A B x : L) : L := t * (a + ((A - x) / B) * b)

theorem recover_slope {a b t A B x : L} (ht : t ≠ 0) (hb : b ≠ 0) :
    (regulatorValue a b t A B x / t - a) / b = (A - x) / B := by
  unfold regulatorValue
  rw [mul_div_cancel_left₀ _ ht, add_sub_cancel_left, mul_div_cancel_right₀ _ hb]

theorem recover_frobenius {A B x y : L} (hB : B ≠ 0) (hxy : x ≠ y) :
    (y - x) / ((A - x) / B - (A - y) / B) = B := by
  rw [← sub_div, show A - x - (A - y) = y - x by ring, div_div_eq_mul_div]
  exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hxy.symm)

theorem regulator_mem_iff (S : IntermediateField K L)
    {a b t A B x y : L} (ha : a ∈ S) (hb : b ∈ S) (ht : t ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (ht0 : t ≠ 0) (hb0 : b ≠ 0)
    (hB : B ≠ 0) (hxy : x ≠ y) :
    (regulatorValue a b t A B x ∈ S ∧ regulatorValue a b t A B y ∈ S) ↔
      (A ∈ S ∧ B ∈ S) := by
  constructor
  · rintro ⟨hr, hs⟩
    have hu : (A - x) / B ∈ S := by
      rw [← recover_slope (a := a) ht0 hb0]
      exact S.div_mem (S.sub_mem (S.div_mem hr ht) ha) hb
    have hv : (A - y) / B ∈ S := by
      rw [← recover_slope (a := a) ht0 hb0]
      exact S.div_mem (S.sub_mem (S.div_mem hs ht) ha) hb
    have hmem := S.div_mem (S.sub_mem hy hx) (S.sub_mem hu hv)
    rw [recover_frobenius hB hxy] at hmem
    have hA := S.add_mem (S.mul_mem hu hmem) hx
    rw [div_mul_cancel₀ _ hB, sub_add_cancel] at hA
    exact ⟨hA, hmem⟩
  · rintro ⟨hA, hmem⟩
    exact ⟨S.mul_mem ht (S.add_mem ha (S.mul_mem (S.div_mem (S.sub_mem hA hx) hmem) hb)),
      S.mul_mem ht (S.add_mem ha (S.mul_mem (S.div_mem (S.sub_mem hA hy) hmem) hb))⟩

theorem signed_field_eq {a b t A B x y : L}
    (ha : a ∈ (⊥ : IntermediateField K L)) (hb : b ∈ (⊥ : IntermediateField K L))
    (ht : t ∈ (⊥ : IntermediateField K L)) (hx : x ∈ (⊥ : IntermediateField K L))
    (hy : y ∈ (⊥ : IntermediateField K L)) (ht0 : t ≠ 0) (hb0 : b ≠ 0)
    (hB : B ≠ 0) (hxy : x ≠ y) :
    IntermediateField.adjoin K {regulatorValue a b t A B x, regulatorValue a b t A B y} =
      IntermediateField.adjoin K {A, B} := by
  have hbase {S : IntermediateField K L} {v : L} (h : v ∈ (⊥ : IntermediateField K L)) : v ∈ S := (show (⊥ : IntermediateField K L) ≤ S from bot_le) h
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    apply (regulator_mem_iff _ (hbase ha) (hbase hb) (hbase ht)
      (hbase hx) (hbase hy) ht0 hb0 hB hxy).mpr
    exact ⟨IntermediateField.subset_adjoin K _ (by simp),
      IntermediateField.subset_adjoin K _ (by simp)⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    apply (regulator_mem_iff _ (hbase ha) (hbase hb) (hbase ht)
      (hbase hx) (hbase hy) ht0 hb0 hB hxy).mp
    exact ⟨IntermediateField.subset_adjoin K _ (by simp),
      IntermediateField.subset_adjoin K _ (by simp)⟩

end
end Q484.Signed


