import Q484.JointCrystal.CurveLocalFramePower

open NumberField
namespace Q484.JointCrystal

noncomputable def curveFrameInclusion {F : Type} [Field F] [NumberField F]
    (w : Ideal (𝓞 F)) [w.IsMaximal] : Localization.AtPrime w →ₐ[𝓞 F] F := by
  have hu : ∀ a : w.primeCompl, IsUnit (algebraMap (𝓞 F) F a.val) := by
    intro a
    apply isUnit_iff_ne_zero.mpr
    intro h
    have ha : a.val = 0 := RingOfIntegers.ext h
    exact (show a.val ∉ w from a.property) (ha ▸ w.zero_mem)
  let l : Localization.AtPrime w →+* F :=
    IsLocalization.lift (M := w.primeCompl) (g := algebraMap (𝓞 F) F) hu
  have h (a : 𝓞 F) : l (algebraMap (𝓞 F) (Localization.AtPrime w) a) =
      algebraMap (𝓞 F) F a := IsLocalization.lift_eq hu _
  exact { l with commutes' := h }

end Q484.JointCrystal
