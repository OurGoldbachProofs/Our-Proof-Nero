import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Q484.Projection

universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)

noncomputable def preimageIso : (f ⁻¹ᵁ U).toScheme ≅ pullback U.ι f :=
  (isPullback_morphismRestrict f U).isoPullback

@[reassoc (attr := simp)]
theorem preimageIso_fst :
    (preimageIso f U).hom ≫ pullback.fst U.ι f = f ∣_ U :=
  (isPullback_morphismRestrict f U).isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem preimageIso_snd :
    (preimageIso f U).hom ≫ pullback.snd U.ι f = (f ⁻¹ᵁ U).ι :=
  (isPullback_morphismRestrict f U).isoPullback_hom_snd

theorem isAffineOpen_preimage_of_pullback [IsAffine (pullback U.ι f)] :
    IsAffineOpen (f ⁻¹ᵁ U) :=
  IsAffine.of_isIso (preimageIso f U).hom

end Q484.Projection
