import Q484.Criterion.FrequencyRegisters

namespace Q484.Criterion
open Q484.Compression
open scoped Classical
variable {G : Type} [AddCommGroup G] {n N : ℕ} [NeZero N]
    (S : AddSubgroup G) (f : (Fin n → ZMod N) →+ G) (r : G →+ (Fin n → ZMod N))
    (hr : Function.LeftInverse r f)

noncomputable def registerCosets (hr : Function.LeftInverse r f) :
    S ≃ (S ⧸ ((S ⊓ f.range).comap S.subtype)) × (S.comap f) :=
  cosetLabelEquiv (S.comap f) _ (frequencySubgroup S f r hr)

theorem registerCosets_spec (x : S) :
    let T := (S ⊓ f.range).comap S.subtype
    let e := registerCosets S f r hr
    let y := (cosetRep T (e x).1).val
    r x.val = r y + (e x).2.val ∧
    x.val - f (r x.val) = y - f (r y) := by
  intro T e y
  have h : y + f (e x).2.val = x.val :=
    congrArg Subtype.val (e.symm_apply_apply x)
  have h' : r x.val = r y + (e x).2.val :=
    (congrArg r h).symm.trans (by rw [map_add, hr _])
  refine ⟨h',?_⟩
  rw [h', map_add, ← h]
  abel

end Q484.Criterion
