import Mathlib

namespace Q473Plus.Lie.Nearby

theorem column_basis {V F I : Type} [CommRing V] [IsDomain V] [IsPrincipalIdealRing V]
    [Field F] [Algebra V F] [IsFractionRing V F]
    (Z : Submodule V (I → F)) (hZ : Z.FG) :
    ∃ m : ℕ, ∃ b : Fin m → I → F, LinearIndependent F b ∧
      Z = Submodule.span V (Set.range b) := by
  letI : Module.Finite V Z := Module.Finite.iff_fg.mpr hZ
  letI : Module.Free V Z := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis V Z
  refine ⟨Module.finrank V Z,Z.subtype ∘ b,?_,?_⟩
  · apply (LinearIndependent.iff_fractionRing V F).mp
    exact b.linearIndependent.map' Z.subtype (LinearMap.ker_eq_bot.mpr Z.subtype_injective)
  · rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]

end Q473Plus.Lie.Nearby
