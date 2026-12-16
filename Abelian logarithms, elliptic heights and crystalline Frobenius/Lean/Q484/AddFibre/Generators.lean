import Q484.Geometry.AffineEval

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.AddFibre
noncomputable section

attribute [local instance] sectionAlgebra
variable {K : Type} [Field K] {T U : Over (Spec (.of K))}

theorem algebraMap_top (T : Over (Spec (.of K))) (k : K) :
    algebraMap K Γ(T.left, ⊤) k = T.hom.appTop ((Scheme.ΓSpecIso (.of K)).inv k) := by
  change T.hom.appLE ⊤ ⊤ (by simp) ((Scheme.ΓSpecIso (.of K)).inv k) = _
  rw [show T.hom.appLE ⊤ ⊤ (by simp) = T.hom.appTop from
    Scheme.Hom.appLE_eq_app T.hom (U := ⊤)]

def topPull (p : T ⟶ U) : Γ(U.left, ⊤) →ₐ[K] Γ(T.left, ⊤) where
  toRingHom := p.left.appTop.hom
  commutes' k := by
    change p.left.appTop (algebraMap K Γ(U.left, ⊤) k) = algebraMap K Γ(T.left, ⊤) k
    rw [algebraMap_top, algebraMap_top]
    change (p.left ≫ U.hom).appTop ((Scheme.ΓSpecIso (.of K)).inv k) = _
    rw [Over.w p]

theorem topPull_apply (p : T ⟶ U) (a : Γ(U.left, ⊤)) :
    topPull p a = p.left.appTop a := rfl

theorem hom_ext_generators [IsAffine U.left] {I : Type*} (g : I → Γ(U.left, ⊤))
    (hg : Function.Surjective (MvPolynomial.aeval (R := K) g))
    (p q : T ⟶ U) (h : ∀ i, p.left.appTop (g i) = q.left.appTop (g i)) : p = q := by
  have he : (topPull p).comp (MvPolynomial.aeval (R := K) g) =
      (topPull q).comp (MvPolynomial.aeval (R := K) g) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, topPull_apply, h]
  have ha : p.left.appTop = q.left.appTop := by
    ext a
    obtain ⟨f, rfl⟩ := hg a
    exact DFunLike.congr_fun he f
  apply Over.OverMorphism.ext
  apply (cancel_mono U.left.toSpecΓ).mp
  rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, ha]

end
end Q484.AddFibre
