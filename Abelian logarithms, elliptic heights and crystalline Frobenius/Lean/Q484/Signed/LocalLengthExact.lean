import Mathlib

namespace Q484.Signed

open LocalizedModule

variable {R A B C : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [Module R A] [Module R B] [Module R C] (S : Submonoid R)

noncomputable def signedLocalMap (f : A →ₗ[R] B) :
    LocalizedModule S A →ₗ[Localization S] LocalizedModule S B where
  toFun := IsLocalizedModule.map S (mkLinearMap S A) (mkLinearMap S B) f
  map_add' := map_add _
  map_smul' := by
    intro r x
    rw [RingHom.id_apply, ← IsLocalization.mk'_sec (M := S) (Localization S) r,
      ← Localization.mk_eq_mk']
    induction x using LocalizedModule.induction_on with
    | _ a s =>
      rw [mk_smul_mk, IsLocalizedModule.map_LocalizedModules,
        IsLocalizedModule.map_LocalizedModules, mk_smul_mk, map_smul]

theorem localLength_add (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Module.length (Localization S) (LocalizedModule S B) =
      Module.length (Localization S) (LocalizedModule S A) +
      Module.length (Localization S) (LocalizedModule S C) := by
  apply Module.length_eq_add_of_exact (signedLocalMap S f) (signedLocalMap S g)
  · exact IsLocalizedModule.map_injective S (mkLinearMap S A) (mkLinearMap S B) f hf
  · exact IsLocalizedModule.map_surjective S (mkLinearMap S B) (mkLinearMap S C) g hg
  · exact LocalizedModule.map_exact S f g hfg

end Q484.Signed
