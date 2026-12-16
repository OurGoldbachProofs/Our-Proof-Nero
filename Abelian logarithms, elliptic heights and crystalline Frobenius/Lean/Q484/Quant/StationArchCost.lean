import Q484.Quant.DivisionCost
import Q484.Scales.Paper

namespace Q484.Quant
open Q484.Scales Filter Module

theorem station_arch_cost {m D : ℕ → ℕ} (h : PaperScale m D)
    (k l e : ℕ) (B c : ℝ) :
    ∀ᶠ i in atTop, ∀ {F : Type} [Field F] [NumberField F] (b : ℝ),
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m i ^ l : ℕ) : ℝ)^e →
      b ≤ (m i : ℝ) * smoothR (m i)^c →
      Real.logb 2 (finrank ℚ F : ℝ) +
        Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
          b * ((auxU k (m i) ^ 100 : ℕ) : ℝ) ≤
        (m i : ℝ) * smoothR (m i)^(max c 0 + 2) := by
  let C : ℝ := ((2 * (l * e + 1) : ℕ) : ℝ)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [h.m_top.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop.comp h.m_top).eventually (eventually_ge_atTop B),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (C / Real.log 2)),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2),
    (h.U_R k 100 (show (0 : ℝ) < 1 by norm_num)).def (show (0 : ℝ) < 1 by norm_num)]
    with i hm hB hC hr hu
  intro F _ _ b hf hb
  let R := smoothR (m i)
  have hr2 : 2 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := smoothR_pos _
  have hpow := Real.one_le_rpow hr1 (le_max_right c 0)
  have ht : ((auxU k (m i) ^ 100 : ℕ) : ℝ) ≤ R := by
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_pos (smoothR_pos _)] at hu
    rw [Nat.cast_pow]
    exact hu
  have hfield : C * Real.logb 2 (m i : ℝ) ≤ (m i : ℝ) * R := by
    rw [Real.logb]
    calc
      _ ≤ C * ((m i : ℝ) / Real.log 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          ((Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m i)).trans
            (sub_le_self _ zero_le_one)) h2.le) (by unfold C; positivity)
      _ = (m i : ℝ) * (C / Real.log 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
  have hx : b ≤ (m i : ℝ) * R^(max c 0) :=
    hb.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr1 (le_max_left _ _)) (Nat.cast_nonneg _))
  refine (add_le_add ((division_binary_cost F hm hB hf).trans hfield)
    (mul_le_mul hx ht (Nat.cast_nonneg _) (by positivity))).trans ?_
  change (m i : ℝ) * R + (m i : ℝ) * R^(max c 0) * R ≤ (m i : ℝ) * R^(max c 0 + 2)
  rw [Real.rpow_add hr0, Real.rpow_two, ← mul_assoc, sq]
  calc
    _ ≤ (m i : ℝ) * R^(max c 0) * R + (m i : ℝ) * R^(max c 0) * R :=
      add_le_add (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (Nat.cast_nonneg _) hpow) hr0.le) le_rfl
    _ = (m i : ℝ) * R^(max c 0) * R * 2 := by ring
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hr2 (by positivity)

end Q484.Quant
