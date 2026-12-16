import Q484.General.JetSplit

namespace Q484.General

theorem jet_rank_budget {I X D : Type} [Fintype I] [Fintype X] (T : Finset D)
    (idx : X ≃ I × ↥T) (bad : Finset I) {N C err : ℕ} {R R₀ : ℝ}
    (hbad : bad.card * N^2 ≤ C * Nat.card I)
    (herr : (err : ℝ) * R₀^3 ≤ Fintype.card X)
    (hr : 2 * R^3 ≤ R₀^3) (hn : 0 < N) (hscale : 2 * C * R^3 ≤ (N : ℝ)^2) :
    ((err + bad.card * T.card : ℕ) : ℝ) * R^3 ≤ Fintype.card X := by
  have hX : Fintype.card X = Fintype.card I * T.card := by
    rw [Fintype.card_congr idx, Fintype.card_prod, Fintype.card_coe]
  have hgood : (err : ℝ) * (2 * R^3) ≤ Fintype.card X :=
    (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans herr
  have hd : (bad.card : ℝ) * (N : ℝ)^2 ≤ (C : ℝ) * Fintype.card I := by
    rw [Nat.card_eq_fintype_card] at hbad
    exact_mod_cast hbad
  have hbad' : (bad.card : ℝ) * (2 * R^3) ≤ Fintype.card I := by
    by_cases hc : C = 0
    · have hz : bad.card = 0 := by
        by_contra h
        rw [hc, zero_mul] at hbad
        exact (not_lt_of_ge hbad) (Nat.mul_pos (Nat.pos_of_ne_zero h) (by positivity))
      simp [hz]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < C by positivity)
    calc
      _ = (bad.card : ℝ) * (2 * C * R^3) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _)).trans hd
  have hbad'' := mul_le_mul_of_nonneg_right hbad' (Nat.cast_nonneg (α := ℝ) T.card)
  rw [hX, Nat.cast_mul] at hgood
  rw [hX, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  linarith only [hgood, hbad'']

end Q484.General
