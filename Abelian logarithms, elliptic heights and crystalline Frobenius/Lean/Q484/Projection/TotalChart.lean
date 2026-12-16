import Q484.Projection.TotalTransfer
import Q484.Projection.TotalScalar
import Q484.Projection.TotalGenerators
import Q484.Projection.TotalAffine
import Q484.Projection.TorsorLocalized
import Q484.Geometry.AffineEval

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Q484.Geometry MvPolynomial
namespace Q484.Projection
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {K σ : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
  {V : A.variety.left.Opens} (hV : IsAffineOpen V) (δ : Γ(A.variety.left, V))
  (s : V.toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = V.ι)

def totalRing :
    Γ(E.total.left, E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ) ≃+*
      MvPolynomial (Fin E.degree) (Localization.Away δ) :=
  (preimageRing E.projection.left (A.variety.left.basicOpen δ)).trans
    (torsorLocalized E hV δ s hs)

theorem totalRing_base (r : Γ(A.variety.left,V)) :
    totalRing E hV δ s hs (E.projection.left.app (A.variety.left.basicOpen δ)
      (A.variety.left.presheaf.map (homOfLE (A.variety.left.basicOpen_le δ)).op r)) =
      C (algebraMap Γ(A.variety.left,V) (Localization.Away δ) r) := by
  rw [totalRing, RingEquiv.trans_apply, preimageRing_app, torsorLocalized_res]

def totalEquiv :
    Γ(E.total.left, E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ) ≃ₐ[K]
      MvPolynomial (Fin E.degree) (Localization.Away δ) where
  __ := totalRing E hV δ s hs
  commutes' a := by
    change totalRing E hV δ s hs (algebraMap K _ a) = _
    rw [total_scalar E V δ a, totalRing_base]
    rfl

def totalCoords (x : σ → Localization.Away δ) :
    σ ⊕ Fin E.degree → Γ(E.total.left, E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ) :=
  totalVars (totalEquiv E hV δ s hs) x

theorem totalCoords_surjective (x : σ → Localization.Away δ)
    (h : Function.Surjective (aeval (R := K) x)) :
    Function.Surjective (aeval (R := K) (totalCoords E hV δ s hs x)) :=
  totalVars_surjective (totalEquiv E hV δ s hs) x h

theorem totalEquiv_symm_base (r : Γ(A.variety.left,V)) :
    (totalEquiv E hV δ s hs).symm (C (algebraMap Γ(A.variety.left,V) (Localization.Away δ) r)) =
      E.projection.left.app (A.variety.left.basicOpen δ)
        (A.variety.left.presheaf.map (homOfLE (A.variety.left.basicOpen_le δ)).op r) := by
  apply (totalEquiv E hV δ s hs).injective
  rw [AlgEquiv.apply_symm_apply]
  exact (totalRing_base E hV δ s hs r).symm

end
end Q484.Projection
