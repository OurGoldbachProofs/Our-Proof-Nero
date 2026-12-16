import Q484.Projection.TorsorAffine
import Q484.Projection.Cech

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q484.Projection
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)

theorem affineCechExact : AffineCechExact := by
  intro Y X _ _ p _ _ c h
  exact affineCech p c h

theorem affineLift {T : Over (Spec (.of K))} [IsAffine T.left] (b : T ⟶ A.variety) :
    ∃ s : T ⟶ E.total, s ≫ E.projection = b :=
  lift_of_affineCech E affineCechExact b

theorem affineSection {U : Scheme.{0}} [IsAffine U] (f : U ⟶ A.variety.left) :
    ∃ s : U ⟶ E.total.left, s ≫ E.projection.left = f := by
  let T := Over.mk (f ≫ A.variety.hom)
  let b : T ⟶ A.variety := Over.homMk f rfl
  have : IsAffine T.left := ‹IsAffine U›
  obtain ⟨s, hs⟩ := affineLift E b
  exact ⟨s.left, congrArg (fun a : T ⟶ A.variety => a.left) hs⟩

theorem affineProjection : IsAffineHom E.projection.left :=
  affine_projection_of_affineCech E affineCechExact

def affineTrivialization {T : Over (Spec (.of K))} [IsAffine T.left] (b : T ⟶ A.variety) :
    pullback T.hom (kernelTest K E.degree).hom ≅ pullback b.left E.projection.left :=
  torsorIso E (affineLift E b).choose b (affineLift E b).choose_spec

theorem affineTrivialization_fst {T : Over (Spec (.of K))} [IsAffine T.left]
    (b : T ⟶ A.variety) :
    (affineTrivialization E b).hom ≫ pullback.fst b.left E.projection.left =
      pullback.fst T.hom (kernelTest K E.degree).hom :=
  torsorIso_fst E _ _ _

end
end Q484.Projection
