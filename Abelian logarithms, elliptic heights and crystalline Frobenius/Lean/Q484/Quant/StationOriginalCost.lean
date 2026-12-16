import Q484.Scales.UpperEnvelope
import Q484.Scales.CriterionBudget

namespace Q484.Quant
open Q484.Scales Filter

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem station_original_cost {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (c : ℝ) (e : ℕ) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let q := upperQ α (m i) (D i)
      ∀ (fieldCount : ℕ) (rows M : ℝ), fieldCount ≤ m i ^ e →
        0 ≤ rows → rows ≤ (2 : ℝ)^(U^110) → 0 ≤ M →
        M ≤ (2 : ℝ)^((m i : ℝ) * smoothR (m i)^c) →
        fieldCount * (2 : ℝ)^(-(q : ℤ)) * (rows * M^(U^100)) ≤
          (2 : ℝ)^(-((U : ℝ)^390)) := by
  filter_upwards [h.upper_envelope hk ha c, h.m_top.eventually (grid_size hk e),
    h.absorb k 8 (↑(390 : ℕ)) 0 (show 0 < α/2 by positivity),
    h.m_top.eventually (eventually_ge_atTop 1), h.D_top.eventually (eventually_gt_atTop 0)]
    with i env hgrid h390 hm hd
  intro U q fieldCount rows M hf hr hr' hM hM'
  obtain ⟨hu, h12, _, _, _, hq⟩ := env
  let W := (m i : ℝ) * smoothR (m i)^c
  have hw : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (smoothR_pos _).le _)
  have hu1 : 1 ≤ (U : ℝ) := by exact le_trans (by norm_num) hu
  have hm1 : 1 ≤ (m i : ℝ) := by exact_mod_cast hm
  simp only [Real.rpow_natCast, Real.rpow_zero, mul_one] at h390
  have hbig : 8 * (U : ℝ)^390 ≤ (q : ℝ) :=
    h390.trans ((le_mul_of_one_le_left (by linarith only [h12] :
      0 ≤ (D i : ℝ)^(α/2)) hm1).trans (upperQ_bounds (by omega : 0 < m i) hd h12).1)
  have ht : W * (U : ℝ)^100 ≤ (q : ℝ) / 8 := by
    change 8 * (W + W * (U : ℝ)^100 + (U : ℝ)^350) ≤ (q : ℝ) at hq
    linarith only [hq, hw, pow_nonneg (zero_le_one.trans hu1) 350]
  have hfc : (fieldCount : ℝ) ≤ (2 : ℝ)^(U : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hf.trans hgrid
  have hrow : rows ≤ (2 : ℝ)^((U : ℝ)^110) := by
    rw [← Nat.cast_pow, Real.rpow_natCast]
    exact hr'
  have hz : (2 : ℝ)^(-(q : ℤ)) = (2 : ℝ)^(-(q : ℝ)) := by
    rw [zpow_neg, zpow_natCast, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  rw [hz]
  calc
    _ ≤ (2 : ℝ)^(U : ℝ) * (2 : ℝ)^(-(q : ℝ)) *
        ((2 : ℝ)^((U : ℝ)^110) * ((2 : ℝ)^W)^(U^100)) := by
      gcongr
    _ ≤ _ := by
      rw [← Real.rpow_natCast ((2 : ℝ)^W) (U^100),
        ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2), Nat.cast_pow]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hu' : (U : ℝ) ≤ (U : ℝ)^390 := by
        simpa using pow_le_pow_right₀ hu1 (by decide : 1 ≤ 390)
      linarith only [hbig, ht, hu', pow_le_pow_right₀ hu1 (by decide : 110 ≤ 390),
        Nat.cast_nonneg (α := ℝ) q]

end Q484.Quant
