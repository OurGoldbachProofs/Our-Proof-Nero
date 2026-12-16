import Q484.Projection.ProjectiveChartConstants

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

variable {ι F : Type} [Field F] (X : Over (Spec (.of F)))
    (e : X.left ⟶ space ι F) [IsClosedImmersion e]
    (he : e ≫ projection ι F = X.hom) (i : ι)

include he in
theorem chartPullback_projection :
    ((affine_U F i).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U F i).ι ≫ X.hom =
      Spec.map (CommRingCat.ofHom
        ((e.app (U F i)).hom.comp ((chartEquiv F i).toRingHom.comp C))) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec e (affine_U F i)
    ((affine_U F i).preimage e) le_rfl
  rw [Scheme.Hom.appLE_eq_app] at h
  change _ = Spec.map (CommRingCat.ofHom ((chartEquiv F i).toRingHom.comp C) ≫ e.app (U F i))
  rw [Spec.map_comp, ← chart_projection, ← Category.assoc (affine_U F i).isoSpec.inv]
  change _ = Spec.map (e.app (U F i)) ≫ (affine_U F i).fromSpec ≫ projection ι F
  rw [← Category.assoc (Spec.map (e.app (U F i))), h, Category.assoc, he]
  exact (Category.assoc _ _ _).symm

include he in
theorem chartPullback [Finite ι] :
    ∃ _ : Algebra F Γ(X.left, e ⁻¹ᵁ U F i),
      Algebra.FiniteType F Γ(X.left, e ⁻¹ᵁ U F i) ∧
      ((affine_U F i).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U F i).ι ≫ X.hom =
        Spec.map (CommRingCat.ofHom (algebraMap F Γ(X.left, e ⁻¹ᵁ U F i))) ∧
      ∃ q : poly F i →ₐ[F] Γ(X.left, e ⁻¹ᵁ U F i), Function.Surjective q ∧
        ∀ p, q p = e.app (U F i) (chartEquiv F i p) := by
  let a := (e.app (U F i)).hom.comp ((chartEquiv F i).toRingHom.comp C)
  let _ := a.toAlgebra
  let q : poly F i →ₐ[F] Γ(X.left, e ⁻¹ᵁ U F i) :=
    { (e.app (U F i)).hom.comp (chartEquiv F i).toRingHom with
      commutes' := fun _ => rfl }
  have hq : Function.Surjective q :=
    (e.app_surjective (U F i) (affine_U F i)).comp (chartEquiv F i).surjective
  exact ⟨a.toAlgebra, Algebra.FiniteType.of_surjective q hq,
    chartPullback_projection X e he i, q, hq, fun _ => rfl⟩

end Q484.Projection.ProjectiveChart
