import Q484.Quant.StationArchCost
import Q484.Quant.StationIdealCost

namespace Q484.Quant
open NumberField Q484.Readout Q484.Scales Filter Module
open scoped NumberField

theorem station_ideal_budget {m D : ℕ → ℕ} (h : PaperScale m D)
    (l e : ℕ) (B c : ℝ) :
    ∀ᶠ i in atTop, ∀ {F : Type} [Field F] [NumberField F]
      (bits rows window : ℕ) (E : Ideal (𝓞 F)), E ≠ ⊥ →
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B * ((m i ^ l : ℕ) : ℝ)^e →
      ((rows*window+2 : ℕ) : ℝ) * (2 * bits +
        Real.logb 2 (Ideal.absNorm E : ℝ) / (finrank ℚ F : ℝ)) ≤
        (m i : ℝ) * smoothR (m i)^c →
      let J := Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}
      discCost (((J^2 * E)^(rows*window+2) : Ideal (𝓞 F)) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) + Real.logb 2 3 ≤
        (m i : ℝ) * smoothR (m i)^(max c 0 + 4) := by
  filter_upwards [station_arch_cost h 1 l e B c,
    (tendsto_natCast_atTop_atTop.comp h.m_top).eventually (eventually_ge_atTop (Real.logb 2 3)),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2)] with i harch hm hr
  intro F _ _ bits rows window E hE hf hb J
  have h2 : 2 ≤ smoothR (m i) := hr
  have h1 : 1 ≤ smoothR (m i) := by linarith
  have h0 := smoothR_pos (m i)
  have hp : 0 ≤ max c 0 + 2 := by linarith [le_max_right c (0 : ℝ)]
  have hfield := harch (F := F) 0 hf (by positivity)
  rw [zero_mul, add_zero] at hfield
  have hcost := hb.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1
      (show c ≤ max c 0 + 2 by linarith [le_max_left c (0 : ℝ)])) (Nat.cast_nonneg _))
  have hlog : Real.logb 2 3 ≤ (m i : ℝ) * smoothR (m i)^(max c 0 + 2) :=
    le_trans hm (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow h1 hp))
  have heq := stationIdealCost bits rows window E hE
  dsimp only at heq
  unfold J
  rw [heq]
  refine (add_le_add (add_le_add hfield hcost) hlog).trans ?_
  rw [show max c 0 + 4 = (max c 0 + 2) + 2 by ring, Real.rpow_add h0 (max c 0 + 2) 2, Real.rpow_two,
    ← mul_assoc]
  have hsq : (3 : ℝ) ≤ smoothR (m i)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hsq
    (by positivity : 0 ≤ (m i : ℝ) * smoothR (m i)^(max c 0 + 2))]

end Q484.Quant
