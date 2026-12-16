import Q484.Scales.Paper
import Q484.MovingCompare.Spaces

namespace Q484.NodeVary

open Filter Q484.Scales Q484.MovingCompare

theorem stopping_exponent (d k : ℕ) :
    1 / ((100 * d ^ k * k : ℕ) : ℝ) = exponent d k := by
  simp [exponent]

theorem stopping_b_pos {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    0 < 100 * d ^ k * k := by positivity

/-- The stopping precision suffices at the actual sampled index. -/
theorem stopping_precision {m D n : ℕ → ℕ} (scale : PaperScale m D)
    (hm : ∀ᶠ r in atTop, m r ≤ 2 * n r) (hn : Tendsto n atTop atTop) (d k : ℕ) :
    ∀ᶠ r in atTop, ((2 : ℝ) ^ ((n r) ^ 5))⁻¹ ≤
      (2 : ℝ) ^ (-2 * ((m r : ℝ) * (D r : ℝ) ^ (2 * exponent d k))) := by
  filter_upwards [hm, hn.eventually (eventually_ge_atTop 2),
    (scale.D_m (2 * exponent d k) zero_lt_one).bound zero_lt_one] with r hmr hnr hD
  simp only [Real.rpow_one, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) _) _)] at hD
  have hm' : (m r : ℝ) ≤ 2 * (n r : ℝ) := by exact_mod_cast hmr
  have hn' : (2 : ℝ) ≤ n r := by exact_mod_cast hnr
  have hcube : (2 : ℝ) ^ 3 ≤ (n r : ℝ) ^ 3 := by gcongr
  have hbound : 2 * ((m r : ℝ) * (D r : ℝ) ^ (2 * exponent d k)) ≤ (n r : ℝ) ^ 5 := by
    calc
      _ ≤ 2 * ((2 * (n r : ℝ)) * (2 * (n r : ℝ))) := by
        have h := hD.trans hm'
        gcongr
      _ = (2 : ℝ) ^ 3 * (n r : ℝ) ^ 2 := by ring
      _ ≤ (n r : ℝ) ^ 3 * (n r : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_pow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  rw [neg_mul]
  exact neg_le_neg hbound

end Q484.NodeVary
