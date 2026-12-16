import Q484.Scales.Paper

namespace Q484.FourierCut
open Filter Q484.Scales

theorem chart_keep_scale {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (C : ℕ) :
    ∀ᶠ j in atTop, ∀ {X : Type} [Fintype X] (bad : Finset X),
      bad.card * (m j ^ k)^2 ≤ C * Nat.card X →
      bad.card * ⌊smoothR (m j)⌋₊^40 ≤ Fintype.card X := by
  filter_upwards [((h.R_D ((40 : ℕ) : ℝ) zero_lt_one).trans
    (h.D_m 1 zero_lt_one)).def zero_lt_one,
    h.m_top.eventually (eventually_ge_atTop (C + 1))] with j hj hm
  have hr := smoothR_pos (m j)
  have hs : smoothR (m j)^40 ≤ (m j : ℝ) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ smoothR (m j)^40),
      Nat.abs_cast, one_mul] using hj
  have hm' := Nat.le_self_pow hk.ne' (m j)
  have hp : 0 < m j ^ k := by omega
  have hc : C ≤ m j ^ k := by omega
  have ht : ⌊smoothR (m j)⌋₊^40 ≤ m j ^ k := by
    refine le_trans ?_ hm'
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hr.le) _).trans hs
  intro X inst bad hb
  rw [Nat.card_eq_fintype_card] at hb
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = bad.card * ((m j ^ k) * ⌊smoothR (m j)⌋₊^40) := by ring
    _ ≤ bad.card * (m j ^ k)^2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)
    _ ≤ C * Fintype.card X := hb
    _ ≤ _ := Nat.mul_le_mul_right _ hc

end Q484.FourierCut
