import Q484.Local.ReceivingCost
import Q484.Smooth.IdealNorm
import Q484.Smooth.Ideal

namespace Q484.PositiveSection
open Q484.Local Q484.Smooth Q484.Division NumberField
open scoped NumberField

def letterRates {K F X S : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (W : ℝ) (Z : S → Matrix X X F) : Prop :=
  (∀ v i j k, ‖algebraMap F (receiveField F p place v) (Z i j k)‖ ≤ (2:ℝ)^W) ∧
  (∀ (τ : F →+* ℂ) i j k, ‖τ (Z i j k)‖ ≤ (2:ℝ)^W) ∧
  ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ normalizedLogNorm J ≤ W * Real.log 2 ∧
    ∀ i j k, IdealClears J (Z i j k)

end Q484.PositiveSection
