import Q484.Scales.Absorption
import Q484.Scales.CoordinateSize
import Q484.Stopping.IndexCard

namespace Q484.Stopping
open Filter Q484.Scales Q484.Smooth
open scoped Classical

theorem node_size {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) (c : ℕ) :
    ∀ᶠ i in atTop, let N := (m i)^k
      let L := (1+⌈(X (m i))^3⌉₊)^k
      ∀ [NeZero N] {σ κ Y W : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]
        [Fintype Y] [Fintype W] (full : Finset σ) {H : ℕ}
        (S : AddSubgroup (κ → ZMod N)) [Fintype S], S.index = m i →
        ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card (jetOrder (m i))) ≃ Fin H) →
        (Y ≃ Fin H × (↥full → Fin (m i) × Multiplicative S)) →
        k * Fintype.card κ ≤ c → full.card ≤ L → (fullᶜ).card ≤ L →
        Fintype.card W ≤ (m i)^(c*L) → Fintype.card Y ≤ 2^(auxU k (m i) / 2) := by
  filter_upwards [h.precision_square 0 ((40:ℕ):ℝ), h.m_top.eventually
    (coordinate_size_varying hk c), h.m_top.eventually (eventually_gt_atTop 0)]
    with i hj hsize hm
  intro N L nz σ κ Y W _ _ _ _ _ full H S _ hi idx e hc hf hp hw
  have hJ : jetOrder (m i) ≤ m i ^ 2 := by
    apply Nat.ceil_le.mpr
    simpa only [precision,mul_zero,Real.rpow_zero,mul_one,Real.rpow_natCast,Nat.cast_pow] using hj
  have hcol : Fintype.card (Multiplicative (κ → ZMod N)) = (m i)^(k * Fintype.card κ) := by
    rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative (κ → ZMod N) ≃ _),
      Fintype.card_fun, ZMod.card, pow_mul]
  have hΛ : Fintype.card (Multiplicative S) ≤ (m i)^c :=
    calc
      _ ≤ m i * Fintype.card (Multiplicative S) := Nat.le_mul_of_pos_left _ hm
      _ = (m i)^(k * Fintype.card κ) := (index_card_multiplicative S _ hi).symm.trans hcol
      _ ≤ _ := Nat.pow_le_pow_right hm hc
  exact hsize full idx e rfl rfl hΛ hJ hf hp hw

end Q484.Stopping
