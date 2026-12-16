import Q484.Scales.CoordinateSize
import Q484.Scales.Absorption
import Q484.Scales.PhysicalLimit

namespace Q484.Stopping
open Q484.Scales Filter Real

theorem node_extras {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) (k₃ : ℕ) {z : ℝ} (hz : 42 ≤ z) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let R := smoothR (m i)
      let L₀ := (1+⌈(X (m i))^3⌉₊)^k
      (((m i)^k : ℕ) : ℝ) ≤ (2:ℝ)^(R^z) ∧
      (jetOrder (m i):ℝ) ≤ (m i:ℝ)*R^z ∧
      (∀ n : ℕ, n ≤ L₀ → (n:ℝ) ≤ (2:ℝ)^(R^z)) ∧
      U/2 ≤ (m i)^4 ∧ (k₃:ℝ) ≤ R^z ∧ L₀ ≤ U := by
  have hk' : 0 < k := by omega
  have ht := smooth_top.comp h.m_top
  filter_upwards [h.physical_limit hk', h.jet_order,
    h.m_top.eventually (coordinate_half_varying hk' 1),
    h.m_top.eventually (grid_size hk' k), h.m_top.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop 2), ht.eventually (eventually_ge_atTop (k₃:ℝ)),
    (h.U_R k 1 (show 0 < z by linarith)).def zero_lt_one]
    with i hs hj hv hg hm hr hk₃ hu
  let U := auxU k (m i)
  let R := smoothR (m i)
  let L₀ := (1+⌈(X (m i))^3⌉₊)^k
  have hr' : 2 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have hR : R ≤ R^z := by
    simpa using Real.rpow_le_rpow_of_exponent_le hr1 (show (1:ℝ) ≤ z by linarith)
  have hp : 0 < R := by linarith
  have hu' : (U:ℝ) ≤ R^z := by
    change ‖(U:ℝ)^(1:ℝ)‖ ≤ 1 * ‖R^z‖ at hu
    simpa only [Real.rpow_one, one_mul, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_pos (Real.rpow_pos_of_pos hp z)] using hu
  have hpow : ((2^U : ℕ) : ℝ) ≤ (2:ℝ)^(R^z) := by
    push_cast
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu'
  have hl : L₀ ≤ U/2 := by
    rw [one_mul] at hv
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hm L₀).trans hv)
  have hum : U ≤ m i := (Nat.le_self_pow (by decide : 500 ≠ 0) U).trans hs.2.1
  refine ⟨(Nat.cast_le.mpr hg).trans hpow, hj.2.trans ?_, ?_,
    (Nat.div_le_self U 2).trans (hum.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)),
    (show (k₃:ℝ) ≤ R from hk₃).trans hR, hl.trans (Nat.div_le_self _ _)⟩
  · change 2 * (m i:ℝ) * R^40 ≤ (m i:ℝ) * R^z
    calc
      _ ≤ R * (m i:ℝ) * R^40 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg _)) (by positivity)
      _ = (m i:ℝ) * R^41 := by rw [pow_succ R 40]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        simpa only [Real.rpow_natCast] using
          Real.rpow_le_rpow_of_exponent_le hr1 (show ((41:ℕ):ℝ) ≤ z by norm_num; linarith)
  · intro n hn
    exact (Nat.cast_le.mpr (hn.trans (hl.trans ((Nat.div_le_self _ _).trans
      (Nat.lt_two_pow_self (n := U)).le)))).trans hpow

end Q484.Stopping
