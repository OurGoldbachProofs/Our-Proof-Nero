import Mathlib

namespace Q484.Rank

open Module

/-- In the maximal-rank argument, lift a basis of the image to the source.
The extra vector outside the image occupies the index `none`. -/
theorem extract_independent {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (U : Submodule ℚ V) [FiniteDimensional ℚ U]
    (F : V →ₗ[ℚ] W) (v : W) (hv : v ∉ U.map F) :
    ∃ f : Fin (finrank ℚ (U.map F)) → U,
      LinearIndependent ℚ (fun i : Option (Fin (finrank ℚ (U.map F))) =>
        i.elim v (fun j => F (f j))) := by
  classical
  let b := Module.finBasis ℚ (U.map F)
  have lift_basis : ∀ j, ∃ x : U, F x = (b j : W) := by
    intro j
    obtain ⟨x, hx, he⟩ := (b j).property
    exact ⟨⟨x, hx⟩, he⟩
  choose f hf using lift_basis
  refine ⟨f, linearIndependent_option.mpr ⟨?_, ?_⟩⟩
  · change LinearIndependent ℚ (fun j => F (f j))
    simp_rw [hf]
    exact b.linearIndependent.map' (U.map F).subtype
      (LinearMap.ker_eq_bot.mpr (U.map F).subtype_injective)
  · change v ∉ Submodule.span ℚ (Set.range (fun j => F (f j)))
    intro h
    apply hv
    refine (Submodule.span_le.mpr ?_ : Submodule.span ℚ
      (Set.range (fun j => F (f j))) ≤ U.map F) h
    rintro _ ⟨j, rfl⟩
    exact ⟨f j, (f j).property, rfl⟩

end Q484.Rank
