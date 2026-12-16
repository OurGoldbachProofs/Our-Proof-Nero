import Q484.Signed.SelmerDualTensor
import Q484.Signed.KummerDualBase
import Q484.Signed.LocalBlocks

namespace Q484.Signed
open Module
open scoped TensorProduct
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

/-- The Kummer sequence and restriction are used before dualizing or inverting p.
The only change-of-scalars identification required is on the localized source. -/
theorem selmer_fitting_equality {p : ℕ} [Fact p.Prime]
    {A C S B U : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup S]
    [AddCommGroup B] [AddCommGroup U] [Module ℚ_[p] U] [FiniteDimensional ℚ_[p] U]
    [Module ℤ_[p] (KummerChar A)]
    [Module ℤ_[p] (KummerChar C)] [Module.Finite ℤ_[p] (KummerChar C)]
    [Module ℤ_[p] (KummerChar S)] [Module.Finite ℤ_[p] (KummerChar S)]
    (X : B →+ B) [Module ℤ_[p] (dualCoinv X)]
    (res : S →+ X.ker) (hinj : Function.Injective res)
    (T : Module.End ℚ_[p] U) (hn : IsNilpotent T)
    (base : (U ⧸ LinearMap.range T) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] dualCoinv X))
    (f : C →+ S) (g : S →+ A) (hf : Function.Injective f)
    (hex : Function.Exact f g) (hg : Function.Surjective g)
    (hr : finrank ℚ_[p] U = finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] KummerChar C)) :
    Finite A ∧ T = 0 := by
  have hfin : Module.Finite ℤ_[p] (KummerChar A) := Module.Finite.of_injective
    (padicAutomatic p (kummerPull g)) (kummerDualExact f g hf hex hg).1
  let pull : dualCoinv X →+ KummerChar S :=
    (selmerDual (AddCircle (1 : ℚ)) res).comp
      (selmerCoinvariants (AddCircle (1 : ℚ)) X).toAddMonoidHom
  have hpull : Function.Surjective (padicAutomatic p pull) :=
    selmerCoinvariants_surjective (AddCircle (1 : ℚ)) X res hinj
  let d := ((padicAutomatic p pull).baseChange ℚ_[p]).comp base.toLinearMap
  have hs : Function.Surjective d :=
    (LinearMap.baseChange_surjective ℚ_[p] hpull).comp base.surjective
  obtain ⟨i,j,hi,he,hj⟩ := kummerDualBase p f g hf hex hg
  obtain ⟨hz,_,htr⟩ := selmer_kummer_equality T d hs i j hi he hj hr
  have hcard : Finite (KummerChar A) := shaFiniteOfRationalization hz
  exact ⟨finite_of_finite_dual (AddMonoidHom.id (KummerChar A))
    characterTargetSeparates characterTargetFinite, signed_nilpotent_zero T hn htr.1⟩

end Q484.Signed
