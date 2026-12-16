import Q484.Projection.CechPushout

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Projection
noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {Y X : Scheme.{0}} [IsAffine Y] [IsAffine X]

private theorem cechTestPoint {T : CommRingCat.{0}} (u : Γ(Y, ⊤) ⟶ T) :
    ∃ a : Spec T ⟶ Y, a.appTop = u ≫ (Scheme.ΓSpecIso T).inv := by
  refine ⟨Spec.map u ≫ Y.isoSpec.inv, ?_⟩
  have h : Y.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv := by
    apply (cancel_epi (Scheme.ΓSpecIso Γ(Y, ⊤)).hom).mp
    rw [Iso.hom_inv_id, ← Scheme.toSpecΓ_appTop]
    change Y.isoSpec.hom.appTop ≫ Y.isoSpec.inv.appTop = _
    rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
    rfl
  rw [Scheme.Hom.comp_appTop, h, Scheme.ΓSpecIso_inv_naturality]

/-- Every additive Čech one-cocycle for a faithfully flat map of affine schemes
is a difference of the two pullbacks of one global section. -/
theorem affineCech (p : Y ⟶ X) [Flat p] [Surjective p]
    (c : Γ(pullback p p, ⊤))
    (h : ∀ (Z : Scheme.{0}) (a b d : Z ⟶ Y)
        (hab : a ≫ p = b ≫ p) (hbd : b ≫ p = d ≫ p),
      (pullback.lift a b hab).appTop c + (pullback.lift b d hbd).appTop c =
        (pullback.lift a d (hab.trans hbd)).appTop c) :
    ∃ v : Γ(Y, ⊤), c = (pullback.snd p p).appTop v - (pullback.fst p p).appTop v := by
  have sq := isPushout_appTop_of_isPullback (IsPullback.of_hasPullback p p)
  have hf := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (f := p)).mp
    ⟨inferInstance, inferInstance⟩
  refine cechPushout _ _ _ sq hf c ?_
  intro T f g k hfg hgk
  choose a ha using fun u : Γ(Y, ⊤) ⟶ T => cechTestPoint (Y := Y) u
  have hp (u v : Γ(Y, ⊤) ⟶ T) (huv : p.appTop ≫ u = p.appTop ≫ v) :
      a u ≫ p = a v ≫ p := by
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ha, ha,
      ← Category.assoc, huv, Category.assoc]
  have hl (u v : Γ(Y, ⊤) ⟶ T) (huv : p.appTop ≫ u = p.appTop ≫ v) :
      sq.desc u v huv ≫ (Scheme.ΓSpecIso T).inv =
        (pullback.lift (a u) (a v) (hp u v huv)).appTop := by
    apply sq.hom_ext
    · rw [← Category.assoc, sq.inl_desc, ← Scheme.Hom.comp_appTop, pullback.lift_fst, ha]
    · rw [← Category.assoc, sq.inr_desc, ← Scheme.Hom.comp_appTop, pullback.lift_snd, ha]
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso T).inv).injective
  rw [map_add, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    ← CommRingCat.comp_apply, hl, hl, hl]
  exact h (Spec T) (a f) (a g) (a k) (hp f g hfg) (hp g k hgk)

end
end Q484.Projection
