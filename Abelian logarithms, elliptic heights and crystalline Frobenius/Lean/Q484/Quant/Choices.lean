import Mathlib

namespace Q484.Quant
open Filter

/-- The default need only be admissible eventually. This allows us to
fill in unselected levels without changing an eventual assertion. -/
theorem eventually_all_choices {α : Type*} (ok result : ℕ → α → Prop)
    (base : ℕ → α) (hb : ∀ᶠ i in atTop, ok i (base i))
    (h : ∀ f : ℕ → α, (∀ᶠ i in atTop, ok i (f i)) → ∀ᶠ i in atTop, result i (f i)) :
    ∀ᶠ i in atTop, ∀ x, ok i x → result i x := by
  classical
  let bad := fun i => ∃ x, ok i x ∧ ¬ result i x
  let f := fun i => if hi : bad i then Classical.choose hi else base i
  have hf : ∀ᶠ i in atTop, ok i (f i) := by
    filter_upwards [hb] with i hi
    unfold f
    split
    · next hbad => exact (Classical.choose_spec hbad).1
    · exact hi
  filter_upwards [h f hf] with i hi
  intro x hx
  by_contra hn
  have he : bad i := ⟨x,hx,hn⟩
  unfold f at hi
  rw [dif_pos he] at hi
  exact (Classical.choose_spec he).2 hi

end Q484.Quant
