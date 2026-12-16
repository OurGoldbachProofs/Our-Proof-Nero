import Q484.Geometry.AffineEval

open CategoryTheory AlgebraicGeometry
namespace Q484.AddGraph
noncomputable section

attribute [local instance] Q484.Geometry.sectionAlgebra

/-- Restricting algebra generators to a closed subscheme of an affine chart
    generates the whole ring of global sections over the original field. -/
theorem closedGen {K R I : Type} [Field K] [CommRing R] [Algebra K R]
    (T : Over (Spec (.of K))) (m : T.left ⟶ Spec (.of R)) [IsClosedImmersion m]
    (hm : m ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) = T.hom)
    (x : I → R) (hx : Function.Surjective (MvPolynomial.aeval (R := K) x)) :
    Function.Surjective (MvPolynomial.aeval (R := K)
      (fun i => m.appTop ((Scheme.ΓSpecIso (.of R)).inv (x i)))) := by
  have hc : CommRingCat.ofHom (algebraMap K R) ≫
      ((Scheme.ΓSpecIso (.of R)).inv ≫ m.appTop) =
      (Scheme.ΓSpecIso (.of K)).inv ≫ T.hom.appLE ⊤ ⊤ (by simp) := by
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      ← Scheme.Hom.comp_appTop, hm]
    exact congrArg (fun f => (Scheme.ΓSpecIso (.of K)).inv ≫ f)
      (Scheme.Hom.appLE_eq_app T.hom (U := ⊤)).symm
  let pull : R →ₐ[K] Γ(T.left, ⊤) :=
    { ((Scheme.ΓSpecIso (.of R)).inv ≫ m.appTop).hom with
      commutes' := fun c => ConcreteCategory.congr_hom hc c }
  have he : MvPolynomial.aeval (R := K)
      (fun i => m.appTop ((Scheme.ΓSpecIso (.of R)).inv (x i))) =
      pull.comp (MvPolynomial.aeval (R := K) x) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, AlgHom.comp_apply, MvPolynomial.aeval_X]
    rfl
  rw [he]
  intro s
  obtain ⟨t, ht⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine m).2 s
  obtain ⟨p, hp⟩ := hx ((Scheme.ΓSpecIso (.of R)).hom t)
  refine ⟨p, ?_⟩
  rw [AlgHom.comp_apply, hp]
  exact (congrArg (fun u => m.appTop u)
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).hom_inv_id t)).trans ht

end
end Q484.AddGraph
