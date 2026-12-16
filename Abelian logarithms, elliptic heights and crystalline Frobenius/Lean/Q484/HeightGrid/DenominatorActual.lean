import Q484.HeightGrid.DenominatorScale
import Q484.Scales.CriterionBudget

namespace Q484.HeightGrid
open Q484.Scales Filter

theorem jetLength_actual {m D : ℕ → ℕ} (s : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (c : ℕ) (C : ℝ) (hC : 40 ≤ C) :
    ∀ᶠ i in atTop,
      let W := (m i : ℝ) * smoothR (m i)^C
      ∀ cut degree : ℕ, (cut : ℝ) ≤ W → (degree : ℝ) ≤ W →
        (jetLength c cut degree (jetOrder (m i)) : ℝ) ≤
          (m i : ℝ) * smoothR (m i)^(C+1) ∧
        (c+1)*cut ≤ 2^(auxU k (m i)) ∧ jetOrder (m i) ≤ 2^(auxU k (m i)) := by
  filter_upwards [s.jet_order, s.precision_square 0 (C+1),
    (smooth_top.comp s.m_top).eventually (eventually_ge_atTop ((c:ℝ)+12)),
    s.m_top.eventually (eventually_ge_atTop 1), s.m_top.eventually (grid_size hk 2)]
    with i hj hs hr hm hsize
  intro W cut degree hcut hdeg
  have hR : (c:ℝ)+12 ≤ smoothR (m i) := hr
  have h1 : 1 ≤ smoothR (m i) := by linarith [Nat.cast_nonneg (α := ℝ) c]
  have hw : 1 ≤ W := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
    (Real.one_le_rpow h1 (by linarith))
  have hjet : (jetOrder (m i) : ℝ) ≤ 2 * W := by
    refine hj.2.trans ?_
    unfold W
    rw [mul_assoc, ← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num; exact hC))
      (Nat.cast_nonneg _)) (by norm_num)
  have hlen : (jetLength c cut degree (jetOrder (m i)) : ℝ) ≤
      (m i : ℝ) * smoothR (m i)^(C+1) := by
    rw [Real.rpow_add (smoothR_pos _), Real.rpow_one, ← mul_assoc]
    change _ ≤ W * smoothR (m i)
    unfold jetLength
    push_cast
    linarith only [hcut, hdeg, hjet, hw, mul_le_mul_of_nonneg_left hcut
      (Nat.cast_nonneg (α := ℝ) c), mul_le_mul_of_nonneg_left hR (zero_le_one.trans hw)]
  simp only [precision, mul_zero, Real.rpow_zero, mul_one] at hs
  have hnat : jetLength c cut degree (jetOrder (m i)) ≤ (m i)^2 := by
    exact_mod_cast hlen.trans hs
  refine ⟨hlen, ?_⟩
  have h := hnat.trans hsize
  unfold jetLength at h
  omega

end Q484.HeightGrid
