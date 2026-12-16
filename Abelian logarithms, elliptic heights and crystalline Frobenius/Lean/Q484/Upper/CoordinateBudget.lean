import Mathlib

namespace Q484.Upper

theorem coordinateLabelCard {σ Λ : Type} [DecidableEq σ] [Fintype Λ] (full : Finset σ)
    {m N b n : ℕ} (hn : n = b * full.card)
    (hm : m * Fintype.card Λ = N ^ b) :
    Fintype.card (↥full → Fin m × Λ) = Fintype.card (Fin n → Fin N) := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, hm, hn, pow_mul]

set_option maxHeartbeats 1600000 in
/-- After identifying the two presentations of the same state, the
label deficit vanishes. The remaining two terms are fractions of the
state dimension, with the first measured in units of the grid size. -/
theorem coordinateBudget {σ Λ X X₀ : Type} [DecidableEq σ] [Fintype Λ] [Fintype X] [Fintype X₀]
    (full : Finset σ) {H m N b n k : ℕ} [NeZero N]
    (e₁ : X ≃ Fin H × (↥full → Fin m × Λ))
    (e₀ : (X₀ × (Fin k → Fin N)) ≃ Fin H × (↥full → Fin m × Λ))
    (hn : n = b * full.card) (hm : m * Fintype.card Λ = N ^ b)
    (hX : 0 < Fintype.card X) (radius r : ℕ) (ρ : ℝ) :
    (((H * Fintype.card (Fin n → Fin N) * radius +
      (H * ((Fintype.card (↥full → Fin m × Λ) - Fintype.card (Fin n → Fin N)) * N) +
        k * (Fintype.card (X₀ × (Fin k → Fin N)) * (2^k * (k*m))) +
        k * (3*2^k) * r * N) : ℕ) : ℝ) ≤ ρ * N) ↔
    ((radius : ℝ) + k * ((2 : ℝ)^k * (k * (m : ℝ)))) / N +
      k * (3 * (2 : ℝ)^k) * ((r : ℝ) / Fintype.card X) ≤ ρ / Fintype.card X := by
  have labels := coordinateLabelCard (Λ := Λ) full hn hm
  have card := Fintype.card_congr e₁
  rw [Fintype.card_prod, Fintype.card_fin, labels] at card
  have states := Fintype.card_congr (e₀.trans e₁.symm)
  rw [labels, Nat.sub_self, zero_mul, mul_zero, zero_add, ← card, states]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hx : (0 : ℝ) < Fintype.card X := by exact_mod_cast hX
  push_cast
  field_simp
  constructor <;> intro h <;> linarith only [h]

end Q484.Upper
