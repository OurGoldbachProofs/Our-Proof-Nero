import Q484.Stopping.TargetBad
import Q484.Stopping.TargetLiftCard
import Q484.Smooth.GlobalShiftLetter

namespace Q484.Stopping
open Q484.Smooth

theorem target_lift (Λ A R G : Type) [Fintype Λ] [Fintype A] [Fintype R]
    [DecidableEq R] [Fintype G] {d J : ℕ} {x : ℝ} {bad : ℕ}
    (hx : 8 ≤ x) (hbad : bad * ⌊x⌋₊^40 ≤ 2 * Fintype.card G)
    (hr : Fintype.card R ≤ ⌈x⌉₊^2) :
    let r₂ := Fintype.card Λ * (Fintype.card A * (Fintype.card R *
      (bad * (jetIndices d J).card) * Fintype.card (JetIndex d J × G) ^ (Fintype.card R - 1)))
    let X := Λ × ((A × (R → G)) × (R → JetIndex d J))
    (r₂:ℝ) / Fintype.card X ≤ (x^18)⁻¹ := by
  intro r₂ X
  have hj : (jetIndices d J).card = Fintype.card (JetIndex d J) := by
    have hc := Fintype.card_congr (globalJetOrder Unit d J)
    simpa using hc.symm
  have hnat : ⌈x⌉₊^18 * r₂ ≤ Fintype.card X :=
    target_lift_card Λ A R G (JetIndex d J) (Nat.mul_le_mul_left bad hj.le)
      (target_bad hx hbad hr)
  have hp : 0 < x := by linarith
  by_cases hX : Fintype.card X = 0
  · rw [hX,Nat.cast_zero,div_zero]
    positivity
  have hX' : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX)
  rw [div_le_iff₀ hX',inv_mul_eq_div,le_div_iff₀ (by positivity : 0 < x^18),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (Nat.le_ceil x) 18)
    (Nat.cast_nonneg r₂)).trans (by exact_mod_cast hnat)

end Q484.Stopping
