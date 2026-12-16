import Q484.Smooth.TensorShift

namespace Q484.Scales
open Q484.Smooth

theorem coordinate_shift_cost {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
    {d k N : ℕ} [NeZero N] (S : Finset (Fin d → ℕ)) (bad : Finset T)
    (e : X ≃ T × ↥S) (u : Fin k → ℤ) {R : ℝ} (hr : 0 < R)
    (hb : 2 * R^3 * bad.card ≤ (Fintype.card T : ℝ))
    (hc : 2 * R^3 * (Fintype.card Y : ℝ) * Fintype.card (Fin k → Fin N) *
      (∑ j, (u j).natAbs : ℕ) ≤ (Fintype.card X : ℝ) * N) :
    bad.card * S.card + Fintype.card Y * (crossingRows N (-u)).card ≤
      ⌊(Fintype.card X : ℝ) / R^3⌋₊ := by
  classical
  have he : (Fintype.card X : ℝ) = (Fintype.card T : ℝ) * S.card := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
  have hb' := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) S.card)
  rw [← he] at hb'
  have hw : ((crossingRows N (-u)).card : ℝ) * N ≤
      (Fintype.card (Fin k → Fin N) : ℝ) * (∑ j, (u j).natAbs : ℕ) := by
    have h := crossingRows_card N (-u)
    simp only [Fintype.card_coe, Pi.neg_apply, Int.natAbs_neg] at h
    exact_mod_cast h
  have hc' : 2 * R^3 * (Fintype.card Y : ℝ) * (crossingRows N (-u)).card ≤
      (Fintype.card X : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (N : ℝ) by exact_mod_cast NeZero.pos N)
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
    rwa [← mul_assoc]
  apply Nat.le_floor
  apply (le_div_iff₀ (by positivity : 0 < R^3)).2
  push_cast
  linarith

theorem coordinate_shift_cost_tau {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
    {d k N : ℕ} [NeZero N] (S : Finset (Fin d → ℕ)) (bad : Finset T)
    (e : X ≃ T × ↥S) (u : Fin k → ℤ) {R : ℝ} (hr : 0 < R)
    (hb : 2 * R^18 * bad.card ≤ (Fintype.card T : ℝ))
    (hc : 2 * R^18 * (Fintype.card Y : ℝ) * Fintype.card (Fin k → Fin N) *
      (∑ j, (u j).natAbs : ℕ) ≤ (Fintype.card X : ℝ) * N) :
    bad.card * S.card + Fintype.card Y * (crossingRows N (-u)).card ≤
      ⌊(Fintype.card X : ℝ) / R^18⌋₊ := by
  have he : (R^6)^3 = R^18 := (pow_mul R 6 3).symm
  rw [← he] at hb hc ⊢
  exact coordinate_shift_cost (Y := Y) S bad e u (pow_pos hr 6) hb hc

end Q484.Scales
