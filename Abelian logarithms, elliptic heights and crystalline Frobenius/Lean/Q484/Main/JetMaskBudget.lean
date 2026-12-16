import Q484.Scales.CoordinateGrid

namespace Q484.Main
open Filter Q484.Scales Q484.Smooth

private theorem jet_fee {U cost size : ℕ} (hU : 0 < U)
    (h : cost ≤ size / (8*U^500)) :
    size / (8*U^500) + cost ≤ size / (4*U^500) := by
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*U^500)).mpr
  refine (Nat.mul_le_mul_right _ (Nat.add_le_add_left h _)).trans ?_
  rw [← two_mul, mul_comm 2, mul_assoc, ← mul_assoc 2 4]
  exact Nat.div_mul_le_self _ _

/-- The rank charged to the unmarked correction stays within the other
half of the node allowance, including the integer rounding. -/
theorem jet_mask_budget {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) (cc : ℕ) :
    ∀ᶠ i in atTop,
    let U := auxU k (m i)
    let R := smoothR (m i)
    let x := gridY (m i)
    ∀ size rank : ℕ, (rank:ℝ)*R^29 ≤ size*(8*(cc:ℝ)) →
      size/(8*U^500) + (waveIndices x).card*(k*(3*2^k)*rank) ≤ size/(4*U^500) := by
  have hk' : 0 < k := by omega
  filter_upwards [scale.coordinate_grid hk' (b := 1) zero_lt_one,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (max 1 (8*(cc:ℝ))))]
    with i grid large
  intro U R x size rank h
  have hR : 1 ≤ R := (le_max_left _ _).trans large
  have hc : 8*(cc:ℝ) ≤ R := (le_max_right _ _).trans large
  have charge : (rank:ℝ)*R^3 ≤ size := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hR)
    rw [mul_assoc, ← pow_succ]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide : 3+1 ≤ 29))
      (Nat.cast_nonneg rank)).trans (h.trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg size)))
  have hU : 0 < U := lt_of_lt_of_le (by decide : 0 < 1024) grid.1
  apply jet_fee hU
  rw [← mul_assoc]
  exact (grid.2.2.2.2.2.2.2.2.2.2 size rank rank charge charge).2

end Q484.Main
#print axioms Q484.Main.jet_mask_budget
