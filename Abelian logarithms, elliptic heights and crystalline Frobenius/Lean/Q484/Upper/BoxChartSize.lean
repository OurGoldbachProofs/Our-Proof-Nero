import Q484.Readout.GridComplete
import Q484.Scales.Absorption

namespace Q484.Upper
open Q484.Readout Q484.Scales Filter

theorem boxChartSize {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ}
    (hk : 0 < k) (n cₚ : ℕ) :
    ∀ᶠ j in atTop, ∀ [NeZero (m j ^ k)] (bad : Finset (FullGrid (Fin n) (m j ^ k))),
      bad.card * (m j ^ k)^2 ≤ (n+1)*(2*cₚ) * Nat.card (FullGrid (Fin n) (m j ^ k)) →
      bad.card * ⌊smoothR (m j)⌋₊^40 ≤ Fintype.card (FullGrid (Fin n) (m j ^ k)) := by
  filter_upwards [scale.precision_square 0 ((40:ℕ):ℝ),
    scale.m_top.eventually (eventually_ge_atTop ((n+1)*(2*cₚ))),
    scale.m_top.eventually (eventually_ge_atTop 1)] with j hp hc hm
  intro inst bad hbad
  simp only [precision, mul_zero, Real.rpow_zero, mul_one, Real.rpow_natCast] at hp
  have hfloor := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _)
    (Nat.floor_le (smoothR_pos (m j)).le) 40
  have hsize : m j * ⌊smoothR (m j)⌋₊^40 ≤ m j ^ 2 := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg (m j))).trans hp
  have htotal : (n+1)*(2*cₚ) * ⌊smoothR (m j)⌋₊^40 ≤ (m j ^ k)^2 :=
    ((Nat.mul_le_mul_right _ hc).trans hsize).trans
      (Nat.pow_le_pow_left (le_self_pow₀ hm hk.ne') 2)
  rw [Nat.card_eq_fintype_card] at hbad
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (pow_pos hm k) 2)
  calc
    _ = bad.card * (m j ^ k)^2 * ⌊smoothR (m j)⌋₊^40 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hbad
    _ = Fintype.card (FullGrid (Fin n) (m j ^ k)) *
        ((n+1)*(2*cₚ) * ⌊smoothR (m j)⌋₊^40) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ htotal

end Q484.Upper
