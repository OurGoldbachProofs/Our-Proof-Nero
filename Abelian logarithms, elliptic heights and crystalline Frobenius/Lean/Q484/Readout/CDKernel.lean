import Mathlib

namespace Q484.Readout

variable {A T : Type*} [AddMonoid A] [AddMonoid T]

/-- The endomorphism of the product that keeps only the second factor. -/
def cdSecondProjection : A × T →+ A × T where
  toFun x := (0, x.2)
  map_zero' := rfl
  map_add' := by intro x y; exact Prod.ext (zero_add 0).symm rfl

/-- Pointwise description of the common kernel at the marked point (R,0).
The density input is required only for endomorphisms in the chosen set. -/
theorem cdKernel_iff (R : A) (endos : Set (A × T →+ A × T))
    (dense : ∀ f ∈ endos, f (R, 0) = 0 → ∀ a : A, f (a, 0) = 0)
    (proj : cdSecondProjection ∈ endos) (x : A × T) :
    (∀ f ∈ endos, f (R, 0) = 0 → f x = 0) ↔ x.2 = 0 := by
  constructor
  · intro h
    exact congrArg Prod.snd (h cdSecondProjection proj rfl)
  · intro hx f hf hR
    have he : x = (x.1, 0) := Prod.ext rfl hx
    rw [he]
    exact dense f hf hR x.1

end Q484.Readout
