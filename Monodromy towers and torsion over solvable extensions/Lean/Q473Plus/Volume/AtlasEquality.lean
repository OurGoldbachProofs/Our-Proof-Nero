import Q473Plus.Volume.AtlasTransfer
import Q473Plus.Volume.SchemeFrames

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]

def CompatibleAtlas {I J : Type} (U : I → X.Opens) (V : J → X.Opens)
    (a : I → X.functionFieldˣ) (b : J → X.functionFieldˣ) : Prop :=
  ∀ i, ∃ w : ∀ j, Γ(X, U i ⊓ V j), ∀ j, ∀ h : Nonempty ((U i ⊓ V j) : X.Opens),
    (↑(a i) : X.functionField) *
      @Scheme.germToFunctionField X _ (U i ⊓ V j) h (w j) = ↑(b j)

variable {I J : Type} (U : I → X.Opens) (V : J → X.Opens)
    [∀ i, Nonempty (U i)] [∀ j, Nonempty (V j)]
    [∀ i, Algebra ℂ Γ(X, U i)] [∀ j, Algebra ℂ Γ(X, V j)]
    (a : I → X.functionFieldˣ) (b : J → X.functionFieldˣ)
    (hU : ∀ i (z : ℂ), X.germToFunctionField (U i) (algebraMap ℂ Γ(X, U i) z) =
      algebraMap ℂ X.functionField z)
    (hV : ∀ j (z : ℂ), X.germToFunctionField (V j) (algebraMap ℂ Γ(X, V j) z) =
      algebraMap ℂ X.functionField z)

theorem atlas_inclusion (aff : ∀ i, IsAffineOpen (U i))
    (cover : ∀ x : X, ∃ j, x ∈ V j) (compat : CompatibleAtlas X U V a b) :
    (⨅ j, LinearMap.range (genericSection X V b j (hV j))) ≤
    (⨅ i, LinearMap.range (genericSection X U a i (hU i))) := by
  intro z hz
  apply (Submodule.mem_iInf _).mpr
  intro i
  obtain ⟨w, hw⟩ := compat i
  have hz' : ∀ j, ∃ t : Γ(X, V j), z = ↑(b j) * X.germToFunctionField (V j) t := by
    intro j
    obtain ⟨t, ht⟩ := (Submodule.mem_iInf _).mp hz j
    exact ⟨t, ht.symm⟩
  obtain ⟨y, hy⟩ := atlas_transfer X V (aff i) (fun x _ => cover x) (a i) b w hw z hz'
  exact ⟨y, hy.symm⟩

theorem atlas_equality (aff : ∀ i, IsAffineOpen (U i)) (aff' : ∀ j, IsAffineOpen (V j))
    (cov : ∀ x : X, ∃ i, x ∈ U i) (cov' : ∀ x : X, ∃ j, x ∈ V j)
    (uv : CompatibleAtlas X U V a b) (vu : CompatibleAtlas X V U b a) :
    (⨅ i, LinearMap.range (genericSection X U a i (hU i))) =
    (⨅ j, LinearMap.range (genericSection X V b j (hV j))) :=
  le_antisymm (atlas_inclusion X V U b a hV hU aff' cov vu)
    (atlas_inclusion X U V a b hU hV aff cov' uv)

end Q473Plus.Volume.Cartier

