import Mathlib

namespace Q484.Curve

private structure DivisionCoordinates (n : ℕ) where
  coords : Fin n → ℚ

theorem divisionShrink (D : Type*) [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D] :
    ∃ (T : Type) (_ : DivisionRing T) (_ : Algebra ℚ T), Nonempty (D ≃ₐ[ℚ] T) := by
  let T := DivisionCoordinates (Module.finrank ℚ D)
  let c : T ≃ (Fin (Module.finrank ℚ D) → ℚ) := ⟨DivisionCoordinates.coords,
    DivisionCoordinates.mk,fun _ => rfl,fun _ => rfl⟩
  let e : T ≃ D := c.trans (Module.finBasis ℚ D).equivFun.symm.toEquiv
  letI : DivisionRing T := e.divisionRing
  letI : Algebra ℚ T := e.algebra ℚ
  exact ⟨T, inferInstance, inferInstance, ⟨(e.algEquiv ℚ).symm⟩⟩

end Q484.Curve

