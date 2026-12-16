import Q484.Corners.LabelEquiv

noncomputable section
namespace Q484.Corners
open Q484.Compression
open scoped Classical
set_option synthInstance.maxSize 2048

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  (r : α × (β × γ) → ℤ)

def productWeight (c : ↥(allSelections α (β × γ))) : ℤ := ∏ i ∈ c.val, r i

theorem productWeight_empty (c : ↥(allSelections α (β × γ))) (hc : c.val = ∅) :
    productWeight r c = 1 := by
  simp [productWeight, hc]

theorem productWeight_full (f : α → β) (g : α → γ) :
    productWeight r (fullPair f g).val = ∏ t, r (t, f t, g t) := by
  change (∏ i ∈ selectionGraph (fun t => (f t, g t)), r i) = _
  rw [selectionGraph, Finset.prod_map] <;> rfl

theorem productWeight_bound (B : ℕ) (hB : 1 ≤ B) (hr : ∀ i, (r i).natAbs ≤ B)
    (c : ↥(allSelections α (β × γ))) :
    (productWeight r c).natAbs ≤ B ^ Fintype.card α := by
  have hc : c.val.card ≤ Fintype.card α := by
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun _ _ => Finset.mem_univ _
    · rintro ⟨a,b⟩ hb ⟨a',b'⟩ hb' he
      change a = a' at he
      subst a'
      exact congrArg (fun z => (a,z)) ((mem_allSelections _).mp c.property a b b' hb hb')
  have h (s : Finset (α × (β × γ))) : (∏ i ∈ s, r i).natAbs ≤ B ^ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Int.natAbs_mul, pow_succ']
      exact Nat.mul_le_mul (hr i) ih
  exact (h c.val).trans (pow_le_pow_right₀ hB hc)

variable (R : Type*) [CommRing R] [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def fullDelta (c : ↥(allSelections α (β × γ))) (f : α → β) (g : α → γ) : R :=
  if c = (fullPair f g).val then 1 else 0

def properDelta (c : ↥(allSelections α (β × γ))) (q : ↥((fullSelectionIndices α (β × γ))ᶜ)) :
    R := if c = q.val then 1 else 0

theorem productWeight_sum_full (f : α → β) (g : α → γ) :
    (∑ c : ↥(allSelections α (β × γ)), (productWeight r c : R) * fullDelta R c f g) =
      ∏ t, (r (t, f t, g t) : R) := by
  rw [Finset.sum_eq_single_of_mem (fullPair f g).val (Finset.mem_univ _)]
  · simp [fullDelta, productWeight_full, Int.cast_prod]
  · intro c _ hc
    simp [fullDelta, hc]

theorem productWeight_sum_proper (q : ↥((fullSelectionIndices α (β × γ))ᶜ)) :
    (∑ c : ↥(allSelections α (β × γ)), (productWeight r c : R) * properDelta R c q) =
      ∏ i ∈ q.val.val, (r i : R) := by
  rw [Finset.sum_eq_single_of_mem q.val (Finset.mem_univ _)]
  · simp [properDelta, productWeight, Int.cast_prod]
  · intro c _ hc
    simp [properDelta, hc]

end Q484.Corners
