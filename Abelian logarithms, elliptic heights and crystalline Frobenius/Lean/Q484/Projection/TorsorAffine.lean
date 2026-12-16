import Q484.Projection.Torsor
import Q484.Projection.TorsorGlue

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q484.Projection
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)

theorem affine_pullback_of_affineCech (hex : AffineCechExact)
    {U : Scheme.{0}} [IsAffine U] (f : U ⟶ A.variety.left) :
    IsAffine (pullback E.projection.left f) := by
  let T := Over.mk (f ≫ A.variety.hom)
  let b : T ⟶ A.variety := Over.homMk f rfl
  have : IsAffine T.left := ‹IsAffine U›
  obtain ⟨s, hs⟩ := lift_of_affineCech E hex b
  have : IsAffine (kernelTest K E.degree).left :=
    inferInstanceAs (IsAffine (Spec (.of (MvPolynomial (Fin E.degree) K))))
  have : IsAffineHom (kernelTest K E.degree).hom := isAffineHom_of_isAffine _
  exact IsAffine.of_isIso (torsorSchemeSquare E s b hs).flip.isoPullback.inv

theorem affine_projection_of_affineCech (hex : AffineCechExact) :
    IsAffineHom E.projection.left := by
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsAffineHom) A.variety.left.affineCover ?_
  intro i
  have := affine_pullback_of_affineCech E hex (A.variety.left.affineCover.f i)
  exact isAffineHom_of_isAffine (pullback.snd E.projection.left (A.variety.left.affineCover.f i))

end
end Q484.Projection
