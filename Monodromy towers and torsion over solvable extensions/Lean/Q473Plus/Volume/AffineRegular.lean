import Q473Plus.Volume.SchemeTransition
import Q473Plus.Volume.FrameRefinement

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]
    {U : X.Opens} [Nonempty U]

set_option backward.isDefEq.respectTransparency false in
theorem affine_regular (hU : IsAffineOpen U) (s : Set Γ(X, U))
    [∀ f : s, Nonempty (X.basicOpen f.val)]
    (cover : U ≤ ⨆ f : s, X.basicOpen f.val) (z : X.functionField) :
    (∃ y : Γ(X, U), z = X.germToFunctionField U y) ↔
      ∀ f : s, ∃ y : Γ(X, X.basicOpen f.val),
        z = X.germToFunctionField (X.basicOpen f.val) y := by
  constructor
  · rintro ⟨y, rfl⟩ f
    exact ⟨_, (overlap_germ X (X.basicOpen_le f.val) y).symm⟩
  intro hz
  have hs : Ideal.span (Set.range fun f : s => f.val) = ⊤ := by
    rw [Subtype.range_coe]
    exact hU.self_le_iSup_basicOpen_iff.mp cover
  refine principal_cover_regular (X.germToFunctionField U).hom z
    (fun f : s => f.val) hs ?_
  intro f
  obtain ⟨y, hy⟩ := hz f
  letI := hU.isLocalization_basicOpen f.val
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f.val y
  refine ⟨n, a, ?_⟩
  have eqn (b : Γ(X, U)) :
      X.germToFunctionField (X.basicOpen f.val)
        (algebraMap Γ(X, U) Γ(X, X.basicOpen f.val) b) = X.germToFunctionField U b :=
    overlap_germ X (X.basicOpen_le f.val) b
  change X.germToFunctionField U f.val ^ n * z = X.germToFunctionField U a
  rw [hy, ← eqn f.val, ← eqn a, mul_comm, ← map_pow, ← map_mul, ha]

end Q473Plus.Volume.Cartier
