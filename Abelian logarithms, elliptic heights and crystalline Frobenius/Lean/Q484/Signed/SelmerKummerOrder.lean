import Q484.Signed.SelmerDualTensor
import Q484.Signed.KummerDualBase
import Q484.Signed.LocalBlocks

namespace Q484.Signed
open Module
open scoped TensorProduct
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

/-- The Kummer sequence and restriction are used before dualizing or inverting p.
The only change-of-scalars identification required is on the localized source. -/
theorem selmer_order_of_kummer {p : ℕ} [Fact p.Prime]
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
    {ι : Type*} [Fintype ι] (e : ι → ℕ)
    (blocks : Basis (Σ i, Fin (e i)) ℚ_[p] U)
    {r : ℕ} (points : Basis (Fin r) ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] KummerChar C))
    {ξ u : PowerSeries ℤ_[p]} (hu : PowerSeries.constantCoeff u ≠ 0)
    (hξ : ξ = (∏ i, PowerSeries.X ^ e i) * u) (ho : ξ.order = r) :
    Finite A ∧ T = 0 ∧
      ∃ d : (U ⧸ LinearMap.range T) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] KummerChar S),
        ∀ χ : B →+ AddCircle (1 : ℚ),
          d (base.symm ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (QuotientAddGroup.mk χ : dualCoinv X))) =
            (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (χ.comp (X.ker.subtype.comp res)) := by
  haveI : Module.Finite ℤ_[p] (KummerChar A) := Module.Finite.of_injective
    (padicAutomatic p (kummerPull g)) (kummerDualExact f g hf hex hg).1
  obtain ⟨d,hd⟩ := restrictionDual_of_coinvariants X res base
  obtain ⟨i,j,hi,he,hj⟩ := kummerDualBase p f g hf hex hg
  obtain ⟨ha,hbij,htr⟩ := selmer_order_of_restriction T d X res hinj
    (fun c => base.symm ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] c)) hd i j hi he hj e blocks points hu hξ ho
  exact ⟨ha,signed_nilpotent_zero T hn htr.1,LinearEquiv.ofBijective d hbij,
    fun χ => hd (QuotientAddGroup.mk χ)⟩

end Q484.Signed

