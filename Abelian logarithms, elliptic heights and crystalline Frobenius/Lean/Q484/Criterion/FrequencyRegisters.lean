import Q484.Upper.Actual
import Q484.Compression.CosetAtom

namespace Q484.Criterion
open scoped Classical
open Q484.Compression Q484.Tensor Q484.Upper
variable {G : Type} [AddCommGroup G] {w N : ℕ} [NeZero N]
  (S : AddSubgroup G) (f : (Fin w → ZMod N) →+ G)
  (r : G →+ (Fin w → ZMod N))

noncomputable def frequencyIntersection (hr : Function.LeftInverse r f) :
    S.comap f ≃ ↥(S ⊓ f.range) where
  toFun x := ⟨f x.val, x.property, ⟨x.val, rfl⟩⟩
  invFun x := ⟨r x.val, by
    change f (r x.val) ∈ S
    have hx := x.property.1
    obtain ⟨a, ha⟩ := x.property.2
    rw [← ha, hr a, ha]
    exact hx⟩
  left_inv x := Subtype.ext (hr x.val)
  right_inv x := by
    apply Subtype.ext
    change f (r x.val) = x.val
    obtain ⟨a,ha⟩ := x.property.2
    rw [← ha, hr a]

noncomputable def frequencySubgroup (hr : Function.LeftInverse r f) :
    S.comap f ≃ (S ⊓ f.range).comap S.subtype :=
  (frequencyIntersection S f r hr).trans {
    toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property⟩
    invFun := fun x => ⟨x.val.val, x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem frequencyRegisters (hr : Function.LeftInverse r f) {m D : ℕ}
    (hm : S.index = m) (hb : FrequencyBudget S f.range D) :
    let T := (S ⊓ f.range).comap S.subtype
    D ≤ (S ⊔ f.range).index ∧
    m * Nat.card (S.comap f) = (S ⊔ f.range).index * N ^ Fintype.card (Fin w) ∧
    Nat.card (S ⧸ T) * ((S ⊔ f.range).index * N ^ w) = Nat.card G ∧
    ∃ e : S ≃ (S ⧸ T) × (S.comap f), ∀ x : S,
      r x.val = r (cosetRep T (e x).1).val + (e x).2.val := by
  intro T
  have hW : Nat.card f.range = N ^ w :=
    (Nat.card_congr (Equiv.ofInjective f hr.injective).symm).trans (grid_card N w)
  refine ⟨hb.1, ?_, ?_, ?_⟩
  · rw [← hm, Nat.card_congr (frequencyIntersection S f r hr), intersection_frequencies,
      hW, Fintype.card_fin]
  · rw [← hW]
    exact coset_frequency_count S f.range
  · let e := cosetLabelEquiv (S.comap f) T (frequencySubgroup S f r hr)
    refine ⟨e, fun x => ?_⟩
    have h : (cosetRep T (e x).1).val + f (e x).2.val = x.val :=
      congrArg Subtype.val (e.symm_apply_apply x)
    exact (congrArg r h).symm.trans (by rw [map_add, hr _])

end Q484.Criterion

