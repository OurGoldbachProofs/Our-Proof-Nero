import Q473Plus.Volume.AtlasEquality

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]

theorem reverse_unit {U V : X.Opens} (a b : X.functionFieldˣ)
    (w : Γ(X, U ⊓ V)ˣ)
    (hw : ∀ h : Nonempty ((U ⊓ V) : X.Opens),
      (↑a : X.functionField) * @Scheme.germToFunctionField X _ (U ⊓ V) h w = ↑b) :
    ∃ t : Γ(X, V ⊓ U), ∀ h : Nonempty ((V ⊓ U) : X.Opens),
      (↑b : X.functionField) * @Scheme.germToFunctionField X _ (V ⊓ U) h t = ↑a := by
  rw [inf_comm V U]
  refine ⟨↑(w⁻¹), ?_⟩
  intro h
  rw [← hw h, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]

theorem compatible_units {I J : Type} (U : I → X.Opens) (V : J → X.Opens)
    (a : I → X.functionFieldˣ) (b : J → X.functionFieldˣ)
    (w : ∀ i j, Γ(X, U i ⊓ V j)ˣ)
    (hw : ∀ i j, ∀ h : Nonempty ((U i ⊓ V j) : X.Opens),
      (↑(a i) : X.functionField) *
        @Scheme.germToFunctionField X _ (U i ⊓ V j) h (w i j) = ↑(b j)) :
    CompatibleAtlas X U V a b ∧ CompatibleAtlas X V U b a := by
  refine ⟨fun i => ⟨fun j => ↑(w i j), hw i⟩, ?_⟩
  intro j
  choose t ht using fun i => reverse_unit X (U := U i) (V := V j)
    (a i) (b j) (w i j) (hw i j)
  exact ⟨t, ht⟩

end Q473Plus.Volume.Cartier
