import Q484.Signed.LocalLengthExact

namespace Q484.Signed
open LocalizedModule

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B]
  [Module R A] [Module R B] (S : Submonoid R)

/-- Local length is unchanged by a module isomorphism, even for infinite length. -/
theorem localLength_equiv (e : A ≃ₗ[R] B) :
    Module.length (Localization S) (LocalizedModule S A) =
      Module.length (Localization S) (LocalizedModule S B) := by
  have h : Function.Bijective (signedLocalMap S e.toLinearMap) := by
    constructor
    · exact IsLocalizedModule.map_injective S (mkLinearMap S A) (mkLinearMap S B)
        e.toLinearMap e.injective
    · exact IsLocalizedModule.map_surjective S (mkLinearMap S A) (mkLinearMap S B)
        e.toLinearMap e.surjective
  exact (LinearEquiv.ofBijective (signedLocalMap S e.toLinearMap) h).length_eq

end Q484.Signed
