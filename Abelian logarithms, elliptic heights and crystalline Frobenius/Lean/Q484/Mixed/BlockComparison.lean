import Q484.Mixed.Period
import Q484.Readout.Period

namespace Q484.Mixed
open Matrix Q484.Readout

theorem mixed_period_comparison {I T : Type} [Fintype I] [DecidableEq I]
    [Fintype T] [DecidableEq T] (Ω Ψ : Matrix I I ℂ) (h : Ω * Ψ = 1)
    {τ : ℂ} (hτ : τ ≠ 0) (v : I ⊕ T → ℂ) :
    let U := τ • period (T := T) Ψ τ⁻¹
    periodComparison (period Ω τ) v (τ, -(U *ᵥ v), U) =
      (τ, 0, τ • (1 : Matrix (I ⊕ T) (I ⊕ T) ℂ)) := by
  intro U
  have hu : period Ω τ * U = τ • (1 : Matrix (I ⊕ T) (I ⊕ T) ℂ) := by
    unfold U
    rw [Matrix.mul_smul, period_mul Ω Ψ τ τ⁻¹ h (mul_inv_cancel₀ hτ)]
  change (τ, τ • v + period Ω τ *ᵥ (-(U *ᵥ v)), period Ω τ * U) = _
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hu,
    Matrix.smul_mulVec, Matrix.one_mulVec, add_neg_cancel]

end Q484.Mixed
