import Q484.Projection.TotalChart
import Q484.Projection.TotalVector
import Q484.Projection.TotalPoint
import Q484.Projection.TotalValues

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Q484.Geometry MvPolynomial
namespace Q484.Projection
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A)
  {V : A.variety.left.Opens} (hV : IsAffineOpen V) (δ : Γ(A.variety.left, V))
  (s : V.toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = V.ι)
  (y : Over.mk (fieldSpecMap K L) ⟶ E.total)
  (hy : y.left (⊥ : PrimeSpectrum L) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)

def totalBasePoint : Over.mk (fieldSpecMap K L) ⟶ basicTorsorBase δ :=
  Over.homMk (totalPoint E.projection.left (A.variety.left.basicOpen δ) y.left hy ≫
    pullback.fst (A.variety.left.basicOpen δ).ι E.projection.left) (by
      have H := congrArg (fun z => z ≫ A.variety.hom)
        (totalPoint_fst E.projection.left (A.variety.left.basicOpen δ) y.left hy)
      simpa only [basicTorsorBase, Over.mk_hom, Category.assoc, Over.w] using H)

theorem totalBasePoint_projection :
    totalBasePoint E δ y hy ≫ basicTorsorArrow δ = y ≫ E.projection := by
  apply Over.OverMorphism.ext
  exact (Category.assoc _ _ _).trans (totalPoint_fst E.projection.left _ y.left hy)

theorem totalVector_eval (j : Fin E.degree) :
    ambientEval _ y hy ((totalEquiv E hV δ s hs).symm (X j)) =
      (Scheme.ΓSpecIso (.of L)).hom
        (E.torsorDifference y (totalBasePoint E δ y hy ≫ restrictedSection E δ s hs)
          (by rw [Category.assoc, restrictedSection_projection, totalBasePoint_projection]) j) := by
  let : IsAffine (basicTorsorBase δ).left := hV.basicOpen δ
  let t := totalBasePoint E δ y hy
  let b := basicTorsorArrow δ
  let a := restrictedSection E δ s hs
  have hb : a ≫ E.projection = b := restrictedSection_projection E δ s hs
  have ht : t ≫ b = y ≫ E.projection := totalBasePoint_projection E δ y hy
  have hl : totalPoint E.projection.left (A.variety.left.basicOpen δ) y.left hy =
      pullback.lift t.left y.left (congrArg (fun g : Over.mk (fieldSpecMap K L) ⟶ A.variety =>
        g.left) ht) := by
    have hw : t.left ≫ b.left = y.left ≫ E.projection.left :=
      congrArg (fun g : Over.mk (fieldSpecMap K L) ⟶ A.variety => g.left) ht
    apply pullback.hom_ext
    · exact (pullback.lift_fst t.left y.left hw).symm
    · exact (totalPoint_snd E.projection.left _ y.left hy).trans
        (pullback.lift_snd t.left y.left hw).symm
  have hv : preimageRing E.projection.left (A.variety.left.basicOpen δ)
      ((totalEquiv E hV δ s hs).symm (X j)) = (torsorRingIso E a b hb).inv (X j) := by
    apply (torsorLocalized E hV δ s hs).injective
    change totalEquiv E hV δ s hs ((totalEquiv E hV δ s hs).symm (X j)) = _
    rw [AlgEquiv.apply_symm_apply]
    have he := ConcreteCategory.congr_hom (torsorRingIso E a b hb).inv_hom_id (X j)
    change MvPolynomial.X j = MvPolynomial.map (localizedSections hV δ).toRingHom
      ((torsorRingIso E a b hb).hom ((torsorRingIso E a b hb).inv (X j)))
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at he
    rw [he, MvPolynomial.map_X]
  rw [ambientEval_apply, sectionValue_totalPoint, hv, hl]
  exact congrArg (Scheme.ΓSpecIso (.of L)).hom (torsorRingIso_X E a b hb t y ht j)

theorem totalCoords_difference {μ ν : Type} (t : μ → Γ(A.variety.left,V))
    (w : ν → Γ(A.variety.left,V)) :
    let φ := ambientEval V (y ≫ E.projection) ((A.variety.left.basicOpen_le δ) hy)
    (fun j => ambientEval _ y hy (totalCoords E hV δ s hs (localizedFamily δ t w) j)) =
      Sum.elim (Sum.elim (fun j => φ (t j))
        (Sum.elim (fun j => φ (w j)) (fun _ : Unit => (φ δ)⁻¹)))
        (fun j => (Scheme.ΓSpecIso (.of L)).hom
          (E.torsorDifference y (totalBasePoint E δ y hy ≫ restrictedSection E δ s hs)
            (by rw [Category.assoc, restrictedSection_projection, totalBasePoint_projection]) j)) := by
  dsimp only
  rw [totalCoords_eval]
  funext j
  cases j with
  | inl j => rfl
  | inr j => exact totalVector_eval E hV δ s hs y hy j

end
end Q484.Projection
