import Q484.Stopping.SelectedRank
import Q484.Scales.LogScale

namespace Q484.Upper
open Q484.Scales Q484.Stopping Filter

theorem boxRegisterCard {m D : ℕ → ℕ} (scale : PaperScale m D) (k d : ℕ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let β := Fin ⌈X (m i)^3⌉₊
      let t := Fintype.card (Fin k × β)
      t ≤ ⌈R⌉₊^2 ∧ 4*⌈R⌉₊^3*t ≤ ⌈R⌉₊^8 ∧
        Fintype.card (Fin k × β × Fin d) ≤ ⌈R⌉₊^3 := by
  filter_upwards [target_rows scale (Nat.succ_pos k),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop ((max 4 d : ℕ) : ℝ))]
    with i ht hr
  intro R β t
  have hmax : max 4 d ≤ ⌈R⌉₊ := Nat.cast_le.mp (le_trans hr (Nat.le_ceil R))
  have hfour : 4 ≤ ⌈R⌉₊ := (le_max_left _ _).trans hmax
  have hd : d ≤ ⌈R⌉₊ := (le_max_right _ _).trans hmax
  have hsize : t ≤ ⌈R⌉₊^2 := by
    unfold t
    rw [Fintype.card_prod, Fintype.card_fin]
    rw [Fintype.card_prod, Fintype.card_fin] at ht
    exact (Nat.mul_le_mul_right (Fintype.card β) (Nat.le_succ k)).trans ht
  refine ⟨hsize, ?_, ?_⟩
  · calc
      _ ≤ ⌈R⌉₊^3 * ⌈R⌉₊^3 * ⌈R⌉₊^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (hfour.trans (Nat.le_self_pow (by decide) _))) hsize
      _ = _ := by rw [← pow_add, ← pow_add]
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin d, ← mul_assoc,
      pow_succ ⌈R⌉₊ 2]
    unfold t at hsize
    rw [Fintype.card_prod] at hsize
    exact Nat.mul_le_mul hsize hd

end Q484.Upper
