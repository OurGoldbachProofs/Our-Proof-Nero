import Q473Plus.Volume.SchemeTransition

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X]

theorem overlap_nonempty (U V : X.Opens) [hu : Nonempty U] [hv : Nonempty V] :
    Nonempty ((U ⊓ V) : X.Opens) :=
  ⟨⟨genericPoint X, ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hu),
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using hv)⟩⟩

variable [Algebra ℂ X.functionField] {U W : X.Opens} [Nonempty U] [Nonempty W]
    [Algebra ℂ Γ(X, U)] [Algebra ℂ Γ(X, W)]

/-- Scalar compatibility on overlaps follows by injectivity at the generic point. -/
noncomputable def restrictAlg (le : W ≤ U)
    (hu : ∀ c : ℂ, X.germToFunctionField U (algebraMap ℂ Γ(X, U) c) =
      algebraMap ℂ X.functionField c)
    (hw : ∀ c : ℂ, X.germToFunctionField W (algebraMap ℂ Γ(X, W) c) =
      algebraMap ℂ X.functionField c) :
    Γ(X, U) →ₐ[ℂ] Γ(X, W) where
  toRingHom := (X.presheaf.map (homOfLE le).op).hom
  commutes' c := by
    apply X.germToFunctionField_injective W
    change X.germToFunctionField W (X.presheaf.map (homOfLE le).op
      (algebraMap ℂ Γ(X, U) c)) = _
    rw [overlap_germ, hu, hw]

end Q473Plus.Volume.Cartier
