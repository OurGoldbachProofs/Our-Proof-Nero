import Q484.Scales.Absorption
import Q484.Scales.UpperBudget

namespace Q484.Scales
open Filter

theorem PaperScale.upper_envelope {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ i in atTop,
      let U := (auxU k (m i) : ℝ)
      let W := (m i : ℝ) * smoothR (m i)^C
      let H := (D i : ℝ)^(a/2)
      8 ≤ U ∧ 12 ≤ H ∧ 4 * U^102 ≤ H ∧
      2 * W ≤ (m i : ℝ) * H ∧ 5 * U^101 * W ≤ (m i : ℝ) * H ∧
      8 * (W + W*U^100 + U^350) ≤ (upperQ a (m i) (D i) : ℝ) := by
  have hp : 0 < a/2 := by linarith
  filter_upwards [h.m_top.eventually (eventually_gt_atTop 0),
    h.D_top.eventually (eventually_gt_atTop 0),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 8),
    h.threshold hp 12, h.absorb k 4 (↑(102 : ℕ)) 0 hp,
    h.absorb k 24 (↑(101 : ℕ)) C hp, h.absorb k 24 (↑(350 : ℕ)) 0 hp]
    with i hm hd hu h12 h4 h24 h350
  let U := (auxU k (m i) : ℝ)
  let W := (m i : ℝ) * smoothR (m i)^C
  let H := (D i : ℝ)^(a/2)
  have h8 : 8 ≤ U := by unfold U; exact_mod_cast (show 8 ≤ auxU k (m i) from hu)
  have hu1 : 1 ≤ U := by linarith
  have hw : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (smoothR_pos _).le _)
  simp only [Real.rpow_natCast, Real.rpow_zero, mul_one] at h4 h24 h350
  have hcost : 24 * U^101 * W ≤ (m i : ℝ) * H := by
    unfold W U H
    linarith only [mul_le_mul_of_nonneg_left h24 (Nat.cast_nonneg (α := ℝ) (m i))]
  have hm1 : (1 : ℝ) ≤ m i := by exact_mod_cast (show 1 ≤ m i from hm)
  have hbig : 24 * U^350 ≤ (m i : ℝ) * H :=
    h350.trans (le_mul_of_one_le_left (by linarith : 0 ≤ H) hm1)
  have hbase := mul_le_mul_of_nonneg_right (one_le_pow₀ hu1 (n := 101)) hw
  have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by decide : 100 ≤ 101)) hw
  refine ⟨h8, h12, h4, ?_, ?_, ?_⟩
  · linarith only [hbase, hcost, hw]
  · linarith only [hbase, hcost, hw]
  · apply le_trans _ (upperQ_bounds hm hd h12).1
    change 8 * (W + W*U^100 + U^350) ≤ (m i : ℝ) * H
    linarith only [hbase, hpow, hbig, hcost]

end Q484.Scales
