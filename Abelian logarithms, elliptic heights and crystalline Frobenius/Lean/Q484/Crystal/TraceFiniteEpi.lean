import Mathlib

namespace Q484.Crystal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {X Y Z T : Scheme.{u}}

/-- Flat surjections are epimorphisms, including finite flat quotient maps. -/
theorem trace_finite_epi (π : X ⟶ Y) [Flat π] [Surjective π] : Epi π :=
  Flat.epi_of_flat_of_surjective π

theorem trace_finite_cancel (π : X ⟶ Y) [Flat π] [Surjective π]
    {f g : Y ⟶ Z} (h : π ≫ f = π ≫ g) : f = g := by
  have : Epi π := trace_finite_epi π
  exact (cancel_epi π).mp h

/-- Cancellation also works after arbitrary base change. -/
theorem trace_finite_cancel_pullback (π : X ⟶ Y) [Flat π] [Surjective π]
    (t : T ⟶ Y) {f g : T ⟶ Z}
    (h : pullback.snd π t ≫ f = pullback.snd π t ≫ g) : f = g :=
  trace_finite_cancel (pullback.snd π t) h

end Q484.Crystal
