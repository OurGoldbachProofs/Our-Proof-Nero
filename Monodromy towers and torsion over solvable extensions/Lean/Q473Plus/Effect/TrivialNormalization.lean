import Q473Plus.Effect.NormalSections
import Q473Plus.Effect.GeometricResidue

namespace Q473Plus.Effect.Atlas
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
theorem trivial_normalization (f : X ⟶ Y) [QuasiCompact f] [IsSeparated f]
    [IsIntegral Y]
    (normal : ∀ U : Y.Opens, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(Y,U))
    (embed : ∀ U : Y.Opens, IsAffineOpen U → ∀ [Nonempty U],
      letI := (f.app U).hom.toAlgebra
      ∃ j : Γ(X, f ⁻¹ᵁ U) →ₐ[Γ(Y,U)] Y.functionField, Function.Injective j) :
    IsIso f.fromNormalization := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := .isomorphisms _) fun y => ?_
  obtain ⟨_,⟨U,hU,rfl⟩,hy,-⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  have hne : Nonempty U := ⟨⟨y,hy⟩⟩
  have hnormal := normal U hU hne
  have hfrac := functionField_isFractionRing_of_isAffineOpen Y U hU
  letI := (f.app U).hom.toAlgebra
  obtain ⟨j,hj⟩ := embed U hU
  refine ⟨U,hy,(isIso_morphismRestrict_iff_isIso_app _ hU).mpr ?_⟩
  rw [f.fromNormalization_app hU]
  have h : IsIso (CommRingCat.ofHom
      (algebraMap Γ(Y,U) (integralClosure Γ(Y,U) Γ(X, f ⁻¹ᵁ U)))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (normal_sections j hj)
  infer_instance

end Q473Plus.Effect.Atlas

