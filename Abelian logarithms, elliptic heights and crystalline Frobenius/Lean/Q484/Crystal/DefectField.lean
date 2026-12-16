import Mathlib

namespace Q484.Crystal

variable (F : Type) {K α : Type} [Field F] [Field K] [Algebra F K]

noncomputable def periodField (p : α → Set K) (s : Finset α) : IntermediateField F K :=
  IntermediateField.adjoin F (⋃ i ∈ s, p i)

theorem periodField_mono (p : α → Set K) {s t : Finset α} (h : s ⊆ t) :
    periodField F p s ≤ periodField F p t := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  apply IntermediateField.subset_adjoin
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨his, hp⟩ := Set.mem_iUnion.mp hi
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨h his, hp⟩⟩

theorem periodField_union [DecidableEq α] (p : α → Set K) (s t : Finset α) :
    periodField F p (s ∪ t) = periodField F p s ⊔ periodField F p t := by
  have h : (⋃ i ∈ s ∪ t, p i) = (⋃ i ∈ s, p i) ∪ (⋃ i ∈ t, p i) := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_union, Set.mem_union]
    constructor
    · rintro ⟨i, hi | hi, hx⟩
      · exact Or.inl ⟨i, hi, hx⟩
      · exact Or.inr ⟨i, hi, hx⟩
    · rintro (⟨i, hi, hx⟩ | ⟨i, hi, hx⟩)
      · exact ⟨i, Or.inl hi, hx⟩
      · exact ⟨i, Or.inr hi, hx⟩
  unfold periodField
  rw [h, IntermediateField.adjoin_union]

theorem periodField_inter_le [DecidableEq α] (p : α → Set K) (s t : Finset α) :
    periodField F p (s ∩ t) ≤ periodField F p s ⊓ periodField F p t :=
  le_inf (periodField_mono F p Finset.inter_subset_left)
    (periodField_mono F p Finset.inter_subset_right)

theorem trdeg_monotone {A B : IntermediateField F K} (h : A ≤ B) :
    Algebra.trdeg F A ≤ Algebra.trdeg F B := by
  let _ : Algebra.IsAlgebraic (Algebra.adjoin F (Set.univ : Set A)) A := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    constructor
    intro a
    have ha : a ∈ IntermediateField.adjoin F (Set.univ : Set A) :=
      IntermediateField.subset_adjoin F _ (Set.mem_univ _)
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : IntermediateField.adjoin F (Set.univ : Set A))
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := F) (Set.univ : Set A)
  let f : A →ₐ[F] B := IntermediateField.inclusion h
  have hi := hb.1.map' (f := f) f.injective
  rw [← hb.cardinalMk_eq_trdeg]
  simpa using hi.lift_cardinalMk_le_trdeg

end Q484.Crystal
