import Q484.Local.ShiftSelection

namespace Q484.Local
open Finset
open scoped Classical

variable {J I L T : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
  [AddCommGroup I] [Fintype I] [DecidableEq I] [DecidableEq T]

/-- Convert indexed tests into a single set of shifts without any
independence assumption between places. For places outside the sampled
tests the certificate estimate may depend on the chosen shifts. -/
theorem selectTranslateTests (incidence : Finset (J → I))
    (tests : Finset T) (bad : T → Finset I) (c b : ℕ)
    (hb : ∀ t ∈ tests, (bad t).card ≤ b)
    (small : incidence.card +
      (Fintype.card J * Fintype.card J) * Fintype.card I ^ (Fintype.card J - 1) +
      tests.card * ((Fintype.card J).choose c *
        (b ^ c * Fintype.card I ^ (Fintype.card J - c))) <
      Fintype.card I ^ Fintype.card J)
    (good : (J → I) → L → I → Prop)
    (cover : ∀ f ∉ incidence, Function.Injective f → ∀ l x,
      (∃ t ∈ tests, ∀ j, ¬ good f l (x + f j) → f j ∈ bad t) ∨
      (univ.filter fun j => ¬ good f l (x + f j)).card ≤ c) :
    ∃ (f : J → I) (S : Finset I), f ∉ incidence ∧ Function.Injective f ∧
      S = univ.image f ∧ S.Nonempty ∧ S.card = Fintype.card J ∧
      ∀ l x, (S.filter fun y => ¬ good f l (x + y)).card ≤ c := by
  obtain ⟨f, havoid, hinj, htests, _⟩ :=
    select_shifts_and_partition incidence tests bad c b 1 hb small
  refine ⟨f, univ.image f, havoid, hinj, rfl, univ_nonempty.image f,
    (card_image_of_injective _ hinj).trans card_univ, ?_⟩
  intro l x
  let failures := univ.filter fun j => ¬ good f l (x + f j)
  have hf : failures.card ≤ c := by
    rcases cover f havoid hinj l x with ⟨t, ht, he⟩ | hs
    · refine (card_le_card ?_).trans (htests t ht).le
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, he j (mem_filter.mp hj).2⟩
    · exact hs
  refine (card_le_card ?_).trans ((card_image_le (f := f) (s := failures)).trans hf)
  intro y hy
  obtain ⟨hm,hg⟩ := mem_filter.mp hy
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
  exact mem_image.mpr ⟨j, mem_filter.mpr ⟨hj,hg⟩, rfl⟩

end Q484.Local
