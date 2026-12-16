import Q484.Upper.NodeSelectionScale
import Q484.Compression.CollapsedRank

namespace Q484.Upper
open Q484.Compression Q484.Scales Filter
open scoped Classical
set_option maxHeartbeats 1500000

private theorem jetOrderBound (m a b : ℕ) (hr : 2 ≤ smoothR m)
    (ha : (a : ℝ) ≤ smoothR m) (hb : (b : ℝ) ≤ smoothR m) :
    ⌈smoothR m⌉₊ ^ 18 * (a * (b * m)) ≤ jetOrder m := by
  have hp := smoothR_pos m
  have hc : (⌈smoothR m⌉₊ : ℝ) ≤ smoothR m ^ 2 := by
    nlinarith [Nat.ceil_lt_add_one hp.le]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ (smoothR m ^ 2) ^ 18 * (smoothR m * (smoothR m * (m : ℝ))) := by
      gcongr
    _ = (m : ℝ) * smoothR m ^ 38 := by ring
    _ ≤ (m : ℝ) * smoothR m ^ 40 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ smoothR m)
        (by decide : 38 ≤ 40)) (Nat.cast_nonneg _)
    _ ≤ _ := Nat.le_ceil _

theorem targetJetOrder {m D : ℕ → ℕ} (h : PaperScale m D) (k d : ℕ) :
    ∀ᶠ i in atTop,
      let α := Fin k
      let β := Fin ⌈X (m i)^3⌉₊
      let P := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
      let F₁ := collapsedFull P (α → β)
      ⌈smoothR (m i)⌉₊ ^ 18 *
        ((F₁ᶜ).card * (Fintype.card β ^ Fintype.card α * m i)) ≤ jetOrder (m i) := by
  filter_upwards [nodeSelectionScale h (Fin d) k zero_lt_one zero_lt_one,
    nodeSelectionScale h (Fin 1) k zero_lt_one zero_lt_one,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2)] with i hd h₁ hr
  intro α β P F₁
  apply jetOrderBound _ _ _ hr
  · have he : (F₁ᶜ).card = Fintype.card P := by
      simp only [F₁, Finset.card_compl, Fintype.card_sum, collapsedFull,
        Finset.card_map, Finset.card_univ, Nat.add_sub_cancel]
    rw [he]
    have hP : Fintype.card P ≤ Fintype.card ↥(allSelections α (β × Fin d)) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    exact ((Nat.cast_le (α := ℝ)).mpr hP).trans (by simpa only [Real.rpow_one] using hd.1)
  · have hf := Finset.card_le_univ (fullSelectionIndices α (β × Fin 1))
    rw [card_fullSelectionIndices, Fintype.card_prod, Fintype.card_fin 1, mul_one] at hf
    exact ((Nat.cast_le (α := ℝ)).mpr hf).trans (by simpa only [Real.rpow_one] using h₁.1)

end Q484.Upper
