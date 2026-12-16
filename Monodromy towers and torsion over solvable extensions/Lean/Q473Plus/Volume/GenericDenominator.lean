import Q473Plus.Volume.Hartogs

open AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]
    {U : X.Opens} [Nonempty U] [Algebra ℂ Γ(X, U)]
    {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]

theorem generic_denominator (aff : IsAffineOpen U)
    (h : ∀ c : ℂ, X.germToFunctionField U (algebraMap ℂ Γ(X, U) c) =
      algebraMap ℂ X.functionField c)
    (b : X.functionFieldˣ) (m : ℕ) (pull : A →ₗ[ℂ] X.functionField) :
    ∃ d : Γ(X, U), d ≠ 0 ∧ ∀ x : A, ∃ y : Γ(X, U),
      pull x * X.germToFunctionField U d =
        (↑b : X.functionField) ^ m * X.germToFunctionField U y := by
  classical
  letI := functionField_isFractionRing_of_isAffineOpen X U aff
  let f : A →ₗ[ℂ] X.functionField := ((↑b : X.functionField) ^ m)⁻¹ • pull
  let e : Γ(X, U) →ₐ[ℂ] X.functionField :=
    { toRingHom := (X.germToFunctionField U).hom, commutes' := h }
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := ℂ) (M := A))
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors Γ(X, U)) (fun i : ↥s => f i.val)
  let g : A →ₗ[ℂ] X.functionField := (X.germToFunctionField U d.val) • f
  have le : Submodule.span ℂ (s : Set A) ≤
      (LinearMap.range e.toLinearMap).comap g := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨y, hy⟩ := hd ⟨x, hx⟩
    rw [Algebra.smul_def] at hy
    exact ⟨y, hy⟩
  rw [hs] at le
  refine ⟨d.val, mem_nonZeroDivisors_iff_ne_zero.mp d.property, ?_⟩
  intro x
  obtain ⟨y, hy⟩ := le (show x ∈ (⊤ : Submodule ℂ A) from trivial)
  change X.germToFunctionField U y =
    X.germToFunctionField U d.val * (((↑b : X.functionField) ^ m)⁻¹ * pull x) at hy
  refine ⟨y, ?_⟩
  rw [hy]
  field_simp

end Q473Plus.Volume.Cartier
