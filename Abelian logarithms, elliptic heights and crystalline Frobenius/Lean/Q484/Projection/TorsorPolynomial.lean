import Q484.Projection.Torsor

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.AffineSpace
namespace Q484.Projection
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
  {T : Over (Spec (.of K))} (s : T ⟶ E.total) (b : T ⟶ A.variety)

theorem kernelSpaceSquare (T : Over (Spec (.of K))) (n : ℕ) :
    IsPullback (𝔸(Fin n; T.left) ↘ T.left)
      (AffineSpace.map (Fin n) T.hom ≫ (SpecIso (Fin n) (.of K)).hom)
      T.hom (kernelTest K n).hom := by
  refine (isPullback_map (n := Fin n) T.hom).flip.of_iso'
    (Iso.refl _) (Iso.refl _) (SpecIso (Fin n) (.of K)).symm (Iso.refl _)
    ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · rw [Iso.symm_hom, SpecIso_inv_over, Iso.refl_hom, Category.comp_id]
    rfl

def torsorSpaceIso (hs : s ≫ E.projection = b) :
    𝔸(Fin E.degree; T.left) ≅ pullback b.left E.projection.left :=
  (kernelSpaceSquare T E.degree).isoPullback ≪≫ torsorIso E s b hs

theorem torsorSpaceIso_fst (hs : s ≫ E.projection = b) :
    (torsorSpaceIso E s b hs).hom ≫ pullback.fst b.left E.projection.left =
      𝔸(Fin E.degree; T.left) ↘ T.left := by
  rw [torsorSpaceIso, Iso.trans_hom, Category.assoc, torsorIso_fst]
  exact (kernelSpaceSquare T E.degree).isoPullback_hom_fst

variable [IsAffine T.left]

def torsorPolynomialIso (hs : s ≫ E.projection = b) :
    Spec (.of (MvPolynomial (Fin E.degree) Γ(T.left, ⊤))) ≅
      pullback b.left E.projection.left :=
  (isoOfIsAffine (Fin E.degree) T.left).symm ≪≫ torsorSpaceIso E s b hs

theorem torsorPolynomialIso_fst (hs : s ≫ E.projection = b) :
    (torsorPolynomialIso E s b hs).hom ≫ pullback.fst b.left E.projection.left =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : Γ(T.left, ⊤) →+* MvPolynomial (Fin E.degree) Γ(T.left, ⊤))) ≫
          T.left.isoSpec.inv := by
  rw [torsorPolynomialIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    torsorSpaceIso_fst, isoOfIsAffine_inv_over]

end
end Q484.Projection
