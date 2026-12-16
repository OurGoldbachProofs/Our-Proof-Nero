import Mathlib

open CategoryTheory AlgebraicGeometry
namespace Q484.AddFibre
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type u} [Field K] (T : Over (Spec (.of K))) [IsAffine T.left]
    (J : Ideal Γ(T.left, ⊤))

/-- The closed subscheme cut out by an ideal of global functions. -/
def quotientObj : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ T.left.isoSpec.inv ≫ T.hom)

def quotientMap : quotientObj T J ⟶ T :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ T.left.isoSpec.inv)
    (by rw [Category.assoc]; rfl)

instance quotientObj_affine : IsAffine (quotientObj T J).left := by
  change IsAffine (Spec (.of (Γ(T.left, ⊤) ⧸ J)))
  infer_instance

theorem quotientMap_appTop :
    (quotientMap T J).left.appTop =
      CommRingCat.ofHom (Ideal.Quotient.mk J) ≫
        (Scheme.ΓSpecIso (.of (Γ(T.left, ⊤) ⧸ J))).inv := by
  have h : T.left.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(T.left, ⊤)).inv := by
    apply (cancel_epi (Scheme.ΓSpecIso Γ(T.left, ⊤)).hom).mp
    rw [Iso.hom_inv_id, ← Scheme.toSpecΓ_appTop]
    change T.left.isoSpec.hom.appTop ≫ T.left.isoSpec.inv.appTop = _
    rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
    rfl
  change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ T.left.isoSpec.inv).appTop = _
  rw [Scheme.Hom.comp_appTop, h, Scheme.ΓSpecIso_inv_naturality]
  rfl

theorem quotientMap_zero_iff (s : Γ(T.left, ⊤)) :
    (quotientMap T J).left.appTop s = 0 ↔ s ∈ J := by
  rw [quotientMap_appTop, CommRingCat.comp_apply]
  let i := Scheme.ΓSpecIso (.of (Γ(T.left, ⊤) ⧸ J))
  change i.inv (Ideal.Quotient.mk J s) = 0 ↔ _
  constructor
  · intro h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have ht : i.hom (i.inv (Ideal.Quotient.mk J s)) = Ideal.Quotient.mk J s :=
      ConcreteCategory.congr_hom i.inv_hom_id _
    rw [h, map_zero] at ht
    exact ht.symm
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]

end
end Q484.AddFibre
