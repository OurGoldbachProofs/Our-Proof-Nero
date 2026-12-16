import Q484.HeightGrid.DenominatorBudget
import Q484.Scales.UpperEnvelope

namespace Q484.HeightGrid
open Q484.Scales Filter

theorem jetDenominator_scaled {m D : ℕ → ℕ} (s : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ i in atTop,
      let U := (auxU k (m i) : ℝ)
      let W := (m i : ℝ) * smoothR (m i)^C
      let q := upperQ a (m i) (D i)
      ∀ base N c cut degree jet b H t : ℕ, ∀ fieldCost discCost : ℝ,
        0 < base → 0 < N → 0 < b →
        base ≤ H → N ≤ H → (c+1)*cut ≤ H → jet ≤ H → b ≤ H →
        fieldCost ≤ W → discCost ≤ W → (t : ℝ) ≤ U^100 →
        (jetLength c cut degree jet : ℝ) ≤ W → Real.logb 2 (H : ℝ) ≤ U →
        fieldCost + discCost + q +
          t * Real.logb 2 ((jetDenominator base N c cut degree jet * b : ℕ) : ℝ) + q ≤
          (D i : ℝ)^(-a) * 2 * (precision a (m i) (D i) / 3) := by
  filter_upwards [s.upper_envelope hk ha C, s.m_top.eventually (eventually_gt_atTop 0),
    s.D_top.eventually (eventually_gt_atTop 0)] with i henv hm hd
  intro U W q base N c cut degree jet b H t fc dc hb hN hf h₁ h₂ h₃ h₄ h₅ hfc hdc ht hj hlog
  obtain ⟨hu, h12, _, hcost, hgrid, _⟩ := henv
  have hw : 0 ≤ W := (Nat.cast_nonneg _).trans hj
  have hu0 : 0 ≤ U := Nat.cast_nonneg _
  refine upper_grid_budget (normG := Real.log
    ((jetDenominator base N c cut degree jet * b : ℕ) : ℝ)) hm hd h12
    ((show fc + dc ≤ 2 * W by linarith only [hfc, hdc]).trans hcost) ?_
  apply le_trans _ hgrid
  have hjet := (jetDenominator_log_bound (degree := degree) hb hN hf h₁ h₂ h₃ h₄ h₅).trans
    ((mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hj hu0))
  refine (mul_le_mul_of_nonneg_left hjet (Nat.cast_nonneg t)).trans ?_
  refine (mul_le_mul_of_nonneg_right ht (mul_nonneg hw hu0)).trans ?_
  change U^100 * (W * U) ≤ 5 * U^101 * W
  rw [show (101:ℕ) = 100 + 1 by decide, pow_succ U 100,
    mul_assoc (5:ℝ) (U^100 * U) W, mul_assoc (U^100) U W, mul_comm U W]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

end Q484.HeightGrid
