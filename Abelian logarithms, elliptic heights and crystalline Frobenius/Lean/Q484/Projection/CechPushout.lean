import Q484.Projection.Amitsur

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace Q484.Projection
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem cechPushout {R S P : CommRingCat.{0}} (p : R ⟶ S) (l r : S ⟶ P)
    (sq : IsPushout p p l r) (hf : p.hom.FaithfullyFlat) (c : P)
    (h : ∀ (T : CommRingCat.{0}) (f g k : S ⟶ T)
        (hfg : p ≫ f = p ≫ g) (hgk : p ≫ g = p ≫ k),
      sq.desc f g hfg c + sq.desc g k hgk c = sq.desc f k (hfg.trans hgk) c) :
    ∃ s : S, c = r s - l s := by
  let alg := p.hom.toAlgebra
  have hff : Module.FaithfullyFlat R S := hf
  let L : S ⟶ CommRingCat.of (S ⊗[R] S) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let D : S ⟶ CommRingCat.of (S ⊗[R] S) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have q : IsPushout p p L D := CommRingCat.isPushout_tensorProduct R S S
  let e := sq.isoIsPushout S S q
  have hl : l ≫ e.hom = L := sq.inl_isoIsPushout_hom S S q
  have hr : r ≫ e.hom = D := sq.inr_isoIsPushout_hom S S q
  have hc (T : Type) [CommRing T] [Algebra R T] (f g k : S →ₐ[R] T) :
      amitsurEval f g (e.hom c) + amitsurEval g k (e.hom c) = amitsurEval f k (e.hom c) := by
    let a (u : S →ₐ[R] T) : S ⟶ CommRingCat.of T := CommRingCat.ofHom u.toRingHom
    have ha (u v : S →ₐ[R] T) : p ≫ a u = p ≫ a v := by
      ext x
      exact (u.commutes x).trans (v.commutes x).symm
    have hd (u v : S →ₐ[R] T) :
        sq.desc (a u) (a v) (ha u v) = e.hom ≫ CommRingCat.ofHom (amitsurEval u v).toRingHom := by
      apply sq.hom_ext
      · rw [sq.inl_desc, ← Category.assoc, hl]
        ext s
        change u s = amitsurEval u v (s ⊗ₜ[R] 1)
        rw [amitsurEval_tmul, map_one, mul_one]
      · rw [sq.inr_desc, ← Category.assoc, hr]
        ext s
        change v s = amitsurEval u v (1 ⊗ₜ[R] s)
        rw [amitsurEval_tmul, map_one, one_mul]
    have hh := h _ (a f) (a g) (a k) (ha f g) (ha g k)
    rw [hd f g, hd g k, hd f k] at hh
    exact hh
  obtain ⟨s, hs⟩ := amitsur_one (R := R) (S := S) (e.hom c) hc
  refine ⟨s, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  rw [map_sub, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, hr, hl]
  exact hs

end Q484.Projection
