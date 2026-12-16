import Mathlib

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- The algebra structure on affine coordinates is the one induced by the
structural morphism, including the specified comparison with its spectrum. -/
theorem affineSections {F : Type} [Field F] (X : Over (Spec (.of F)))
    [LocallyOfFiniteType X.hom] (U : X.left.Opens) (hU : IsAffineOpen U) :
    ∃ _ : Algebra F Γ(X.left, U), Algebra.FiniteType F Γ(X.left, U) ∧
      hU.isoSpec.inv ≫ U.ι ≫ X.hom =
        Spec.map (CommRingCat.ofHom (algebraMap F Γ(X.left, U))) := by
  let f := hU.isoSpec.inv ≫ U.ι ≫ X.hom
  have hf : LocallyOfFiniteType f := by unfold f; infer_instance
  let φ := Spec.preimage f
  have hφ : LocallyOfFiniteType (Spec.map φ) := by
    rw [show Spec.map φ = f from Spec.map_preimage f]
    exact hf
  have h : RingHom.FiniteType φ.hom := HasRingHomProperty.Spec_iff.mp hφ
  exact ⟨φ.hom.toAlgebra, h, (Spec.map_preimage f).symm⟩

end Q484.Projection
