import Q484.Upper.CoordinateBudget
import Q484.Upper.ActualLoss

namespace Q484.Tensor
open Q484.Smooth Q484.Upper

theorem sampledLoss {σ Λ X X₀ : Type} [DecidableEq σ] [Fintype Λ] [Fintype X] [Fintype X₀]
    (full : Finset σ) {H m N b n k s : ℕ} [NeZero N]
    (e₁ : X ≃ Fin H × (↥full → Fin m × Λ))
    (e₀ : (X₀ × (Fin k → Fin N)) ≃ Fin H × (↥full → Fin m × Λ))
    (hn : n = b * full.card) (hm : m * Fintype.card Λ = N ^ b)
    (hX : 0 < Fintype.card X) (x : ℝ) (rr : ℕ) (ρ : ℝ)
    (hrad : 2^(s-1) * ⌊x^3/2⌋₊ < N)
    (hbudget : (((2^(s-1)*⌊x^3/2⌋₊ : ℕ) : ℝ) + k*((2:ℝ)^k*(k*(m:ℝ)))) / N +
      k*(3*(2:ℝ)^k)*((rr:ℝ)/Fintype.card X) ≤ ρ/Fintype.card X) :
    let loss := fun u : ℤ =>
      H * (Fintype.card (Fin n → Fin N) * u.natAbs +
        (Fintype.card (↥full → Fin m × Λ) - Fintype.card (Fin n → Fin N)) * N) +
      k * (Fintype.card (X₀ × (Fin k → Fin N)) * (2^k * (k*m))) +
        k * (3 * 2^k) * rr * N
    (∀ t : Fin (n*s) × Bool, ∀ u : ℤ, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      u.natAbs < N) ∧
    (∀ t : Fin (n*s) × Bool, ∀ u : ℤ, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      (loss u : ℝ) ≤ ρ * N) := by
  intro loss
  refine ⟨fun t u hu => lt_of_le_of_lt (maxWaveRadius x t u hu) hrad, ?_⟩
  exact actualLoss (n := n) (s := s) (m := m) (k := k) (N := N) x ρ H
    (Fintype.card (↥full → Fin m × Λ)) (Fintype.card (X₀ × (Fin k → Fin N))) rr
    (2^(s-1) * ⌊x^3/2⌋₊) le_rfl
    ((coordinateBudget full e₁ e₀ hn hm hX (2^(s-1) * ⌊x^3/2⌋₊) rr ρ).mpr hbudget)

end Q484.Tensor
