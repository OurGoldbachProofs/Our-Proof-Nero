import Q484.Upper.TargetJetOrder

namespace Q484.PositiveSection
open Filter Q484.Scales Q484.Compression Q484.Upper
open scoped Classical

theorem letterPassiveCard {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ}
    (hk : 0 < k) (d : ℕ) :
    ∀ᶠ i in atTop, let β := Fin ⌈X (m i)^3⌉₊
      let R := smoothR (m i)
      Fintype.card ↥(allSelections (Fin k) (β × Fin d)) ≤ ⌈R⌉₊^(k+3) ∧
      Fintype.card (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)) ≤
        ⌈R⌉₊^(k+3) := by
  filter_upwards [nodeSelectionScale scale (Fin d) k zero_lt_one zero_lt_one,
    nodeSelectionScale scale (Fin 1) k zero_lt_one zero_lt_one,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2)] with i hd h₁ hr
  intro β R
  have hR : 2 ≤ ⌈R⌉₊ := by
    exact_mod_cast (show (2 : ℝ) ≤ (⌈R⌉₊ : ℝ) from le_trans hr (Nat.le_ceil R))
  have hs : Fintype.card ↥(allSelections (Fin k) (β × Fin d)) ≤ ⌈R⌉₊ :=
    Nat.cast_le.mp ((show (Fintype.card ↥(allSelections (Fin k) (β × Fin d)) : ℝ) ≤ R
      by simpa only [Real.rpow_one] using hd.1).trans (Nat.le_ceil R))
  have hf : Fintype.card (Fin k → β) ≤ ⌈R⌉₊ := by
    have hu := Finset.card_le_univ (fullSelectionIndices (Fin k) (β × Fin 1))
    rw [card_fullSelectionIndices, Fintype.card_prod, Fintype.card_fin 1, mul_one] at hu
    rw [Fintype.card_fun]
    refine hu.trans (Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil R)))
    simpa only [Real.rpow_one] using h₁.1
  refine ⟨hs.trans (Nat.le_self_pow (by omega) _), ?_⟩
  rw [Fintype.card_sum]
  have hp : Fintype.card ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ≤
      Fintype.card ↥(allSelections (Fin k) (β × Fin d)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  refine (Nat.add_le_add (hp.trans hs) hf).trans ?_
  rw [← two_mul]
  exact (Nat.mul_le_mul_right _ hR).trans
    ((pow_two _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))

end Q484.PositiveSection
