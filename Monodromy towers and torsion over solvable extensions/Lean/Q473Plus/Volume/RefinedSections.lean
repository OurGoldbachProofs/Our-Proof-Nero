import Q473Plus.Volume.AffineWeights
import Q473Plus.Volume.SchemeFrames

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]
    {I : Type} (U : I → X.Opens) [∀ i, Nonempty (U i)]
    [∀ i, Algebra ℂ Γ(X, U i)]

theorem refined_sections
    (aff : ∀ i, IsAffineOpen (U i))
    (s : ∀ i, Set Γ(X, U i))
    [∀ i, ∀ f : s i, Nonempty (X.basicOpen f.val)]
    (cover : ∀ i, U i ≤ ⨆ f : s i, X.basicOpen f.val)
    (a : I → X.functionFieldˣ) (b : ∀ i, s i → X.functionFieldˣ)
    (w : ∀ i, ∀ f : s i, Γ(X, X.basicOpen f.val)ˣ)
    (hw : ∀ i, ∀ f : s i, (↑(b i f) : X.functionField) *
      X.germToFunctionField (X.basicOpen f.val) (w i f) = ↑(a i))
    (h : ∀ i (z : ℂ), X.germToFunctionField (U i) (algebraMap ℂ Γ(X, U i) z) =
      algebraMap ℂ X.functionField z)
    (z : X.functionField) :
    z ∈ (⨅ i, LinearMap.range (genericSection X U a i (h i))) ↔
      ∀ i, ∀ f : s i, ∃ y : Γ(X, X.basicOpen f.val),
      z = ↑(b i f) * X.germToFunctionField (X.basicOpen f.val) y := by
  rw [Submodule.mem_iInf]
  apply forall_congr'
  intro i
  rw [← weighted_affine_regular X (aff i) (s i) (cover i) (a i) (b i) (w i) (hw i)]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩

end Q473Plus.Volume.Cartier
