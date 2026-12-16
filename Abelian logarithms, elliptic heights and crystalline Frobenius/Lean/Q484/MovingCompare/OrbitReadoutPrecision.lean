import Q484.MovingCompare.OrbitPrecision

namespace Q484.MovingCompare

/-- Precision supplied by paper_translated_readout after tensoring the registers. -/
theorem orbit_readout_precision {p R α loss : ℝ} (hp : 1 ≤ p) (hr : 4 ≤ R)
    (hα : 0 ≤ α) (h : loss ≤ p*R^(α+2+3+2)) :
    let bits := ⌈p*R^(α+2+3+3)⌉₊
    loss + 3*((7*p/4+1)/3) ≤ (bits:ℝ) ∧
    (1/2:ℝ)^bits ≤ (2:ℝ)^(-(p*R)) := by
  intro bits
  have hR : 1 ≤ R := by linarith
  have hbase : p ≤ p*R^(α+2+3+2) := le_mul_of_one_le_right (by linarith)
    (Real.one_le_rpow hR (by positivity))
  have hb : p*R^(α+2+3+2)*R ≤ (bits:ℝ) := by
    rw [mul_assoc,← Real.rpow_add_one (by linarith : R ≠ 0)]
    rw [show α+2+3+2+1 = α+2+3+3 by ring]
    exact Nat.le_ceil _
  constructor
  · linarith only [h,hp,hbase,hb,mul_le_mul_of_nonneg_left hr (zero_le_one.trans (hp.trans hbase))]
  · rw [one_div, inv_pow, ← Real.rpow_natCast (2:ℝ) bits, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg ((mul_le_mul_of_nonneg_right hbase (by linarith : 0 ≤ R)).trans hb))

end Q484.MovingCompare
