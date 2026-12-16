import Mathlib

namespace Q484.Crystal
open Filter

/-- It suffices to check addition against points with general reduction. -/
theorem trace_residue_add_general {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Infinite H]
    (r : G → H) (surj : Function.Surjective r)
    (good : ∀ x, ∀ᶠ t in cofinite, ∀ z, r z = t → r (x + z) = r x + t)
    (x y : G) : r (x + y) = r x + r y := by
  have shift : ∀ᶠ t in cofinite, ∀ z, r z = r y + t → r (x + z) = r x + (r y + t) := by
    have hf : Set.Finite {t | ¬ ∀ z, r z = t → r (x + z) = r x + t} := good x
    exact hf.preimage ((show Function.Injective (fun t : H => r y + t) from
      fun _ _ h => add_left_cancel h).injOn)
  obtain ⟨t,ht,hxy,hx⟩ := ((good y).and ((good (x+y)).and shift)).exists
  obtain ⟨z,hz⟩ := surj t
  suffices e : r (x+y) + t = (r x + r y) + t from add_right_cancel e
  rw [← hxy z hz,add_assoc,hx (y+z) (ht z hz),add_assoc]

end Q484.Crystal
