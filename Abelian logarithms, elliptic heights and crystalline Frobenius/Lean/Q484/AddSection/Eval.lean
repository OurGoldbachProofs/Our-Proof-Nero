import Q484.Geometry.AffineEval

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.AddSection
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L]
attribute [local instance] sectionAlgebra

variable {T : Over (Spec (.of K))} (u : Over.mk (fieldSpecMap K L) ⟶ T)

/-- Evaluation at an extension-valued point over the base field. -/
def ev : Γ(T.left, ⊤) →ₐ[K] L where
  toRingHom := (Scheme.ΓSpecIso (.of L)).hom.hom.comp u.left.appTop.hom
  commutes' k := by
    have hw : u.left ≫ T.hom = fieldSpecMap K L := Over.w u
    have happ : T.hom.appLE ⊤ ⊤ (show ⊤ ≤ T.hom ⁻¹ᵁ ⊤ from le_rfl) =
        T.hom.appTop := Scheme.Hom.appLE_eq_app T.hom (U := ⊤)
    change (Scheme.ΓSpecIso (.of L)).hom (u.left.appTop
      (T.hom.appLE ⊤ ⊤ (by simp) ((Scheme.ΓSpecIso (.of K)).inv k))) = algebraMap K L k
    erw [happ]
    change (Scheme.ΓSpecIso (.of L)).hom ((u.left ≫ T.hom).appTop
      ((Scheme.ΓSpecIso (.of K)).inv k)) = algebraMap K L k
    rw [hw]
    have hc := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K L)))
      ((Scheme.ΓSpecIso (.of K)).inv k)
    exact hc.trans (congrArg (algebraMap K L)
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id k))

theorem ev_apply (s : Γ(T.left, ⊤)) :
    ev u s = (Scheme.ΓSpecIso (.of L)).hom (u.left.appTop s) := rfl

theorem ev_aeval {ι : Type*} (s : ι → Γ(T.left, ⊤)) (p : MvPolynomial ι K) :
    ev u (MvPolynomial.aeval s p) = MvPolynomial.aeval (fun i => ev u (s i)) p :=
  MvPolynomial.comp_aeval_apply s (ev u) p

end
end Q484.AddSection
