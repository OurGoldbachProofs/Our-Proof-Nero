import Q484.Signed.SelmerDualTensor
import Q484.Signed.KummerDualBase

namespace Q484.Signed

/-- The quotient map on actual characters stays surjective after
    rationalization. Its kernel is the rational image of the dual action. -/
theorem selmerCoinvBase (p : ℕ) [Fact p.Prime] {B : Type*} [AddCommGroup B]
    [Module ℤ_[p] (KummerChar B)] (X : B →+ B) [Module ℤ_[p] (dualCoinv X)]
    (E : KummerChar B →ₗ[ℤ_[p]] KummerChar B)
    (π : KummerChar B →ₗ[ℤ_[p]] dualCoinv X)
    (hE : ∀ χ, E χ = χ.comp X) (hπ : ∀ χ, π χ = QuotientAddGroup.mk χ) :
    Function.Surjective (π.baseChange ℚ_[p]) ∧
      LinearMap.ker (π.baseChange ℚ_[p]) = LinearMap.range (E.baseChange ℚ_[p]) := by
  have hs : Function.Surjective π := by
    intro c
    induction c using QuotientAddGroup.induction_on with
    | _ χ => exact ⟨χ, hπ χ⟩
  have he : Function.Exact E π := by
    intro χ
    rw [hπ, QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨ψ, rfl⟩
      exact ⟨ψ, hE ψ⟩
    · rintro ⟨ψ, rfl⟩
      exact ⟨ψ, (hE ψ).symm⟩
  have hb : Function.Exact (E.baseChange ℚ_[p]) (π.baseChange ℚ_[p]) :=
    Module.Flat.lTensor_exact (M := ℚ_[p]) he
  refine ⟨LinearMap.baseChange_surjective ℚ_[p] hs, ?_⟩
  ext x
  exact hb x

end Q484.Signed
