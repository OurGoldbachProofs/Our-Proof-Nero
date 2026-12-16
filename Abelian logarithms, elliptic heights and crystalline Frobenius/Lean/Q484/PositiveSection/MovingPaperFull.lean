import Q484.Upper.TargetJetOrder

namespace Q484.PositiveSection
open Q484.Compression Q484.Scales Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 1200000

private theorem movingPaperJet (M D b : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hm : 1 ≤ M) (hd : 1 ≤ D) (hr : 3 ≤ smoothR M) (hb : (b : ℝ) ≤ smoothR M) :
    ((jetOrder M + b * (M-1) : ℕ) : ℝ) ≤ precision a M D * smoothR M ^ 45 := by
  have hR : 1 ≤ smoothR M := by linarith
  have hp := smoothR_pos M
  have hm' : (1 : ℝ) ≤ M := by exact_mod_cast hm
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hS : (M : ℝ) ≤ precision a M D :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hd' (by positivity))
  have h40 : smoothR M ≤ smoothR M ^ 40 := le_self_pow₀ hR (by decide)
  have h1 : 1 ≤ (M : ℝ) * smoothR M ^ 40 := one_le_mul_of_one_le_of_one_le hm' (hR.trans h40)
  have hJ : (jetOrder M : ℝ) ≤ (M : ℝ) * smoothR M ^ 40 + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (M : ℝ) * smoothR M ^ 40)).le
  have ht : ((M-1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr (Nat.sub_le _ _)
  rw [Nat.cast_add, Nat.cast_mul]
  calc
    _ ≤ ((M : ℝ) * smoothR M ^ 40 + 1) + smoothR M ^ 40 * M :=
      add_le_add hJ (mul_le_mul (hb.trans h40) ht (Nat.cast_nonneg _) (by positivity))
    _ ≤ (M : ℝ) * smoothR M ^ 40 * 3 := by linarith
    _ ≤ (M : ℝ) * smoothR M ^ 40 * smoothR M :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (M : ℝ) * smoothR M ^ 41 := by rw [mul_assoc, ← pow_succ]
    _ ≤ precision a M D * smoothR M ^ 45 :=
      mul_le_mul hS (pow_le_pow_right₀ hR (by decide : 41 ≤ 45)) (by positivity)
        ((Nat.cast_nonneg _).trans hS)

theorem movingPaperFull {m D : ℕ → ℕ} (scale : PaperScale m D) (k d : ℕ) (a p : ℝ)
    (ha : 0 ≤ a) (hp : 50 ≤ p) :
    ∀ᶠ i in atTop,
      let M := m i
      let β := Fin ⌈X M^3⌉₊
      let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
      let full := collapsedFull P₁ (Fin k → β)
      let J := jetOrder M
      (Fintype.card (P₁ ⊕ (Fin k → β)) : ℝ) ≤ Real.exp (smoothR M ^ p) ∧
      ((J + full.card * (M-1) : ℕ) : ℝ) ≤ precision a M (D i) * smoothR M ^ 45 := by
  filter_upwards [nodeSelectionScale scale (Fin d) k zero_lt_one zero_lt_one,
    nodeSelectionScale scale (Fin 1) k zero_lt_one zero_lt_one,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 3),
    scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1)] with i hd h₁ hr hm hD
  intro M β P₁ full J
  have hP : Fintype.card P₁ ≤ Fintype.card ↥(allSelections (Fin k) (β × Fin d)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hP' : (Fintype.card P₁ : ℝ) ≤ smoothR M :=
    ((Nat.cast_le (α := ℝ)).mpr hP).trans (by simpa only [Real.rpow_one] using hd.1)
  have hβ : (Fintype.card (Fin k → β) : ℝ) ≤ smoothR M := by
    have hf := Finset.card_le_univ (fullSelectionIndices (Fin k) (β × Fin 1))
    rw [card_fullSelectionIndices, Fintype.card_prod, Fintype.card_fin 1, mul_one] at hf
    rw [Fintype.card_fun]
    exact ((Nat.cast_le (α := ℝ)).mpr hf).trans (by simpa only [Real.rpow_one] using h₁.1)
  change 3 ≤ smoothR M at hr
  constructor
  · rw [Fintype.card_sum, Nat.cast_add]
    have hpow : smoothR M ^ 2 ≤ smoothR M ^ p := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
    nlinarith [Real.add_one_le_exp (smoothR M ^ p)]
  · apply movingPaperJet M (D i) full.card a ha hm hD hr
    simpa only [full, collapsedFull, Finset.card_map, Finset.card_univ] using hβ

end Q484.PositiveSection

#print axioms Q484.PositiveSection.movingPaperFull
