import Q473Plus.Volume.SchemeFrames

open AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {J : Type} (W : J → Z.Opens) [∀ j, Nonempty (W j)] [∀ j, Algebra ℂ Γ(Z, W j)]
    (hZ : ∀ j (z : ℂ), Z.germToFunctionField (W j) (algebraMap ℂ Γ(Z, W j) z) =
      algebraMap ℂ Z.functionField z)
    (w : J → Z.functionFieldˣ)

noncomputable def atlasSpace : Submodule ℂ Z.functionField :=
  ⨅ j, LinearMap.range (genericSection Z W w j (hZ j))

theorem genericSection_injective (j : J) :
    Function.Injective (genericSection Z W w j (hZ j)) := by
  intro x y h
  exact Z.germToFunctionField_injective (W j) (mul_left_cancel₀ (w j).ne_zero h)

noncomputable def atlasValue (j : J) :
    ↥(atlasSpace Z W hZ w) →ₗ[ℂ] Γ(Z, W j) :=
  (LinearEquiv.ofInjective (genericSection Z W w j (hZ j))
    (genericSection_injective Z W hZ w j)).symm.toLinearMap.comp
      (Submodule.inclusion (iInf_le (fun k => LinearMap.range (genericSection Z W w k (hZ k))) j))

theorem atlasValue_generic (t : ↥(atlasSpace Z W hZ w)) (j : J) :
    genericSection Z W w j (hZ j) (atlasValue Z W hZ w j t) = t.val := by
  let e := LinearEquiv.ofInjective (genericSection Z W w j (hZ j))
    (genericSection_injective Z W hZ w j)
  let y : LinearMap.range (genericSection Z W w j (hZ j)) :=
    ⟨t.val, (iInf_le (fun k => LinearMap.range (genericSection Z W w k (hZ k))) j) t.property⟩
  exact congrArg Subtype.val (e.apply_symm_apply y)

end Q473Plus.Volume.Cartier
