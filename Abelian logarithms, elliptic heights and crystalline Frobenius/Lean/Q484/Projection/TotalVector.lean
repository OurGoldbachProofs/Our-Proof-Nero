import Q484.Projection.TorsorRing
import Q484.Geometry.TorsorDifference

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace Q484.Projection
open Q484.Geometry Q484.Spread
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
  {T : Over (Spec (.of K))} [IsAffine T.left] (s : T ⟶ E.total) (b : T ⟶ A.variety)
  (hs : s ≫ E.projection = b)

open AlgebraicGeometry.AffineSpace in
theorem torsorRingIso_kernelVars (j : Fin E.degree) :
    (torsorRingIso E s b hs).inv (MvPolynomial.X j) =
      ((torsorIso E s b hs).inv ≫ pullback.snd T.hom (kernelTest K E.degree).hom).appTop
        (kernelVars K E.degree j) := by
  change (torsorPolynomialIso E s b hs).inv.appTop
    ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin E.degree) Γ(T.left, ⊤)))).inv
      (MvPolynomial.X j)) = _
  rw [← isoOfIsAffine_inv_appTop_coord T.left j,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    torsorPolynomialIso, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, torsorSpaceIso, Iso.trans_inv]
  rw [← (kernelSpaceSquare T E.degree).isoPullback_inv_snd]
  have hv : (SpecIso (Fin E.degree) (.of K)).hom.appTop (kernelVars K E.degree j) =
      coord (Spec (.of K)) j := by
    unfold kernelVars
    rw [← SpecIso_inv_appTop_coord (.of K) j, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
    rfl
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact congrArg (torsorIso E s b hs).inv.appTop
    (congrArg (kernelSpaceSquare T E.degree).isoPullback.inv.appTop
      ((map_appTop_coord T.hom j).symm.trans
        (congrArg (AffineSpace.map (Fin E.degree) T.hom).appTop hv.symm)))

theorem torsorRingIso_X {V : Over (Spec (.of K))} (t : V ⟶ T) (a : V ⟶ E.total)
    (h : t ≫ b = a ≫ E.projection) (j : Fin E.degree) :
    (pullback.lift t.left a.left (congrArg (fun g : V ⟶ A.variety => g.left) h)).appTop
      ((torsorRingIso E s b hs).inv (MvPolynomial.X j)) =
      E.torsorDifference a (t ≫ s) (by rw [Category.assoc, hs, h]) j := by
  have ha : a ≫ E.projection = (t ≫ s) ≫ E.projection := by rw [Category.assoc, hs, h]
  obtain ⟨u, hu⟩ := exists_kernelTest_map V (E.torsorDifference a (t ≫ s) ha)
  have hm : lift t u ≫ torsorMap E s = a := by
    rw [torsorMap_comp, lift_snd, lift_fst, kernelArrow_comp,
      show coordinates u = E.torsorDifference a (t ≫ s) ha from funext hu,
      E.torsorDifference_spec]
    exact div_mul_cancel a (t ≫ s)
  have he : t.left ≫ b.left = a.left ≫ E.projection.left :=
    congrArg (fun g : V ⟶ A.variety => g.left) h
  have hl : pullback.lift t.left a.left he = (lift t u).left ≫ (torsorIso E s b hs).hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, torsorIso_fst]
      exact congrArg (fun g : V ⟶ T => g.left) (lift_fst t u).symm
    · rw [pullback.lift_snd, Category.assoc, torsorIso_snd]
      exact congrArg (fun g : V ⟶ E.total => g.left) hm.symm
  have hu' : (lift t u).left ≫ pullback.snd T.hom (kernelTest K E.degree).hom = u.left :=
    congrArg (fun g : V ⟶ kernelTest K E.degree => g.left) (lift_snd t u)
  rw [torsorRingIso_kernelVars, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    hl, Category.assoc, Iso.hom_inv_id_assoc, hu']
  exact hu j

end
end Q484.Projection
