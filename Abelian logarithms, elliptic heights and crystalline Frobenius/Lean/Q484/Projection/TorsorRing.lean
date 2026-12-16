import Q484.Projection.TorsorPolynomial

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q484.Projection
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
  {T : Over (Spec (.of K))} [IsAffine T.left] (s : T ⟶ E.total) (b : T ⟶ A.variety)
  (hs : s ≫ E.projection = b)

def torsorRingIso : Γ(pullback b.left E.projection.left, ⊤) ≅
    CommRingCat.of (MvPolynomial (Fin E.degree) Γ(T.left, ⊤)) :=
  let i := torsorPolynomialIso E s b hs
  ({ hom := i.hom.appTop
     inv := i.inv.appTop
     hom_inv_id := by rw [← Scheme.Hom.comp_appTop, i.inv_hom_id]; rfl
     inv_hom_id := by rw [← Scheme.Hom.comp_appTop, i.hom_inv_id]; rfl } :
    Γ(pullback b.left E.projection.left, ⊤) ≅ Γ(_, ⊤)) ≪≫ Scheme.ΓSpecIso _

include hs in
theorem torsorRingIso_constants :
    (pullback.fst b.left E.projection.left).appTop ≫ (torsorRingIso E s b hs).hom =
      CommRingCat.ofHom (MvPolynomial.C :
        Γ(T.left, ⊤) →+* MvPolynomial (Fin E.degree) Γ(T.left, ⊤)) := by
  have h : T.left.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(T.left, ⊤)).inv := by
    apply (cancel_epi (Scheme.ΓSpecIso Γ(T.left, ⊤)).hom).mp
    rw [Iso.hom_inv_id, ← Scheme.toSpecΓ_appTop]
    change T.left.isoSpec.hom.appTop ≫ T.left.isoSpec.inv.appTop = _
    rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
    rfl
  change _ ≫ (torsorPolynomialIso E s b hs).hom.appTop ≫ (Scheme.ΓSpecIso _).hom = _
  rw [← Category.assoc, ← Scheme.Hom.comp_appTop, torsorPolynomialIso_fst,
    Scheme.Hom.comp_appTop, h, Category.assoc, Scheme.ΓSpecIso_naturality]
  exact (Scheme.ΓSpecIso Γ(T.left, ⊤)).inv_hom_id_assoc _

end
end Q484.Projection
