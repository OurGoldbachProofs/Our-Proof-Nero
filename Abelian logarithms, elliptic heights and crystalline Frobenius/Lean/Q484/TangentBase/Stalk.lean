import Mathlib

/-! The stalk description of points with a prescribed closed point. -/

open CategoryTheory AlgebraicGeometry

namespace Q484.TangentBase

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {x : X}

/-- Uniqueness holds for all ring maps since the canonical morphism is mono. -/
lemma stalkMap_injective (a b : X.presheaf.stalk x →+* R)
    (h : Spec.map (CommRingCat.ofHom a) ≫ X.fromSpecStalk x =
         Spec.map (CommRingCat.ofHom b) ≫ X.fromSpecStalk x) : a = b := by
  have e := Spec.map_injective ((cancel_mono (X.fromSpecStalk x)).mp h)
  exact congrArg (fun g : X.presheaf.stalk x ⟶ CommRingCat.of R => g.hom) e

variable [IsLocalRing R] (f : Spec (.of R) ⟶ X) (h : f (IsLocalRing.closedPoint R) = x)

/-- Transport the canonical local homomorphism to the specified stalk. -/
noncomputable def ringMap : X.presheaf.stalk x →+* R :=
  h ▸ (Scheme.stalkClosedPointTo f).hom

instance ringMap_isLocalHom : IsLocalHom (ringMap f h) := by
  subst x
  exact Scheme.isLocalHom_stalkClosedPointTo' f

lemma ringMap_spec :
    Spec.map (CommRingCat.ofHom (ringMap f h)) ≫ X.fromSpecStalk x = f := by
  subst x
  exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk f

end Q484.TangentBase
