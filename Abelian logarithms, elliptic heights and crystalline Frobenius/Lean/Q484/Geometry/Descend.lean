import Q484.Geometry.Limit

namespace Q484.Geometry

variable {P Q F ρ : Type*} [AddCommGroup P] [AddCommGroup Q]
  [NontriviallyNormedField F] [CharZero F] [Fintype ρ]

/-- Uniqueness of normalized limits makes the upstairs map constant
on the fibers of a surjective projection. -/
theorem parameterLimit_descend (p : ℕ) (π : P →+ Q) (hπ : Function.Surjective π)
    (L : P →+ (ρ → F)) (s : Q → ρ → F)
    (h : ∀ x, ParameterLimit (K := F) p s (π x) (L x)) :
    ∃ M : Q →+ (ρ → F), (∀ x, M (π x) = L x) ∧
      ∀ y, ParameterLimit (K := F) p s y (M y) := by
  choose r hr using hπ
  have hrL : ∀ y, ParameterLimit (K := F) p s y (L (r y)) := by
    intro y
    simpa only [hr] using h (r y)
  have he : ∀ x, L (r (π x)) = L x :=
    fun x => parameterLimit_unique p s (π x) (hrL (π x)) (h x)
  refine ⟨{ toFun := fun y => L (r y)
            map_zero' := ?_
            map_add' := ?_ }, he, hrL⟩
  · simpa only [map_zero] using he 0
  · intro y z
    simpa only [map_add, hr] using he (r y + r z)

end Q484.Geometry
