import Q484.Local.DualOpen

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory
universe u

theorem stollDualRange {R : Type u} [CommRing R] {Z : Scheme.{u}}
    (q : Spec (.of (DualNumber R)) ⟶ Z) (V : Z.Opens)
    (h : ⊤ ≤ (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫ q) ⁻¹ᵁ V) :
    ⊤ ≤ q ⁻¹ᵁ V := by
  intro x _
  obtain ⟨y,rfl⟩ := Q484.Local.dualZeroSection_surjective R x
  exact h (show y ∈ (⊤ : (Spec (.of R)).Opens) from trivial)

end Q484.Curve
