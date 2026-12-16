import Q484.Scales.PhysicalLimit

namespace Q484.Upper
open Q484.Scales Filter

theorem towerAux {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 1 ≤ c) :
    ∀ᶠ j in atTop, ∀ X₀ : ℕ, X₀ ≤ 2 ^ (auxU k (m j) / 2) →
      (X₀ : ℝ) ≤ (2 : ℝ) ^ ((m j : ℝ) * smoothR (m j) ^ c) ∧
      (X₀ : ℝ) ≤ (2 : ℝ) ^ ((m j : ℝ) * smoothR (m j) ^ (10*c)) := by
  filter_upwards [scale.physical_limit (show 0 < k by omega),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with j hU hR
  intro X₀ hX
  have hu : auxU k (m j) / 2 ≤ m j :=
    (Nat.div_le_self _ _).trans
      ((Nat.le_self_pow (by decide : 500 ≠ 0) _).trans hU.2.1)
  have hx : (X₀ : ℝ) ≤ (2 : ℝ) ^ (m j) := by
    exact_mod_cast hX.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
  rw [← Real.rpow_natCast] at hx
  have hr : 1 ≤ smoothR (m j) := hR
  have bound (t : ℝ) (ht : 0 ≤ t) :
      (X₀ : ℝ) ≤ (2 : ℝ) ^ ((m j : ℝ) * smoothR (m j) ^ t) :=
    hx.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hr ht)))
  exact ⟨bound c (by linarith), bound (10*c) (by linarith)⟩

theorem towerAuxReal {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 1 ≤ c) :
    ∀ᶠ j in atTop, ∀ X₀ : ℕ, (X₀ : ℝ) ≤ (2 : ℝ) ^ ((auxU k (m j) : ℝ) / 2) →
      (X₀ : ℝ) ≤ (2 : ℝ) ^ ((m j : ℝ) * smoothR (m j) ^ c) ∧
      (X₀ : ℝ) ≤ (2 : ℝ) ^ ((m j : ℝ) * smoothR (m j) ^ (10*c)) := by
  filter_upwards [scale.physical_limit (show 0 < k by omega),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with j hU hR
  intro X₀ hX
  have hu : auxU k (m j) ≤ m j :=
    (Nat.le_self_pow (by decide : 500 ≠ 0) _).trans hU.2.1
  have hx : (X₀ : ℝ) ≤ (2 : ℝ) ^ (m j : ℝ) := by
    refine hX.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    linarith [show (auxU k (m j) : ℝ) ≤ m j from Nat.cast_le.mpr hu,
      Nat.cast_nonneg (α := ℝ) (m j)]
  have hr : 1 ≤ smoothR (m j) := hR
  have bound (t : ℝ) (ht : 0 ≤ t) :
      (X₀ : ℝ) ≤ (2 : ℝ) ^ ((m j : ℝ) * smoothR (m j) ^ t) :=
    hx.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hr ht)))
  exact ⟨bound c (by linarith), bound (10*c) (by linarith)⟩

end Q484.Upper

