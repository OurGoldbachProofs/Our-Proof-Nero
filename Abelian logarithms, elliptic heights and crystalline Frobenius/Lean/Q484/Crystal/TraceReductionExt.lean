import Mathlib

namespace Q484.Crystal
open Filter

/-- A morphism prescribed only on a dense open of the reduction agrees everywhere. -/
theorem trace_reduction_ext {G H D : Type*} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup D] [Infinite H] (r : G →+ H) (surj : Function.Surjective r)
    (f g : G →+ D) (good : ∀ᶠ t in cofinite, ∀ z, r z = t → f z = g z) :
    ∀ x, f x = g x := by
  intro x
  have shift : ∀ᶠ t in cofinite, ∀ z, r z = r x + t → f z = g z := by
    have hf : Set.Finite {t | ¬ ∀ z, r z = t → f z = g z} := good
    exact hf.preimage ((show Function.Injective (fun t : H => r x + t) from
      fun _ _ h => add_left_cancel h).injOn)
  obtain ⟨t,ht,hx⟩ := (good.and shift).exists
  obtain ⟨z,hz⟩ := surj t
  have h := hx (x+z) (by rw [map_add,hz])
  rw [map_add,map_add,ht z hz] at h
  exact add_right_cancel h

end Q484.Crystal
