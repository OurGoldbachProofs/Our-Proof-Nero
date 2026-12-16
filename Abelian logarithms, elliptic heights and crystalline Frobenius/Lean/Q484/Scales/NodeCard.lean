import Q484.Scales.CoordinateSize
import Q484.Scales.Absorption

namespace Q484.Scales
open Filter

theorem PaperScale.node_card {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) (c : ℕ) {z : ℝ} (hz : 42 ≤ z) (c₁ : ℝ) :
    ∀ᶠ i in atTop,
      let L₀ := (1+⌈(X (m i))^3⌉₊)^k
      let R := smoothR (m i)
      (∀ A B t : ℕ, A * (m i^k)^t = B * (m i^k)^k → B ≤ m i^(c*L₀) →
        (A : ℝ) ≤ (2:ℝ)^((m i:ℝ)*R^z)) ∧
      (∀ n : ℕ, (n:ℝ) ≤ R^c₁ → (n:ℝ) ≤ (2:ℝ)^(R^z)) := by
  have hk' : 0 < k := by omega
  have ht := smooth_top.comp h.m_top
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [h.m_top.eventually (coordinate_half_varying hk' c),
    h.m_top.eventually (coordinate_half hk' (k*k)),
    h.m_top.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (c₁ / Real.log 2)),
    (h.U_R k 1 (show 0 < z by linarith)).def zero_lt_one] with i hv hf hm hr hc hu
  intro L₀ R
  have hr₁ : 1 ≤ R := hr
  have hr₀ : 0 < R := by linarith
  constructor
  · intro A B t hcard hB
    have hm' : 0 < m i := hm
    have he : A ≤ 2^(auxU k (m i)) := by
      refine (Nat.le_mul_of_pos_right A (show 0 < (m i^k)^t by positivity)).trans ?_
      rw [hcard, ← pow_mul]
      refine (Nat.mul_le_mul (hB.trans hv) hf).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hu' : (auxU k (m i) : ℝ) ≤ R^z := by
      simpa only [Real.rpow_one, one_mul, Real.norm_eq_abs, Nat.abs_cast,
        abs_of_pos (Real.rpow_pos_of_pos (smoothR_pos (m i)) z)] using hu
    have hm₁ : (1:ℝ) ≤ m i := by exact_mod_cast hm
    have hex := hu'.trans (le_mul_of_one_le_left (Real.rpow_nonneg hr₀.le z) hm₁)
    have hh : (A:ℝ) ≤ (2:ℝ)^(auxU k (m i)) := by exact_mod_cast he
    refine hh.trans ?_
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hex
  · intro n hn
    refine hn.trans ?_
    rw [Real.rpow_def_of_pos hr₀, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      Real.exp_le_exp]
    have hc' : c₁ ≤ R * Real.log 2 := (div_le_iff₀ h₂).mp hc
    have hs : R^2 ≤ R^z := by
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hr₁
        (show ((2:ℕ):ℝ) ≤ z by norm_num; linarith)
    calc
      _ ≤ Real.log R * (R * Real.log 2) :=
        mul_le_mul_of_nonneg_left hc' (Real.log_nonneg hr₁)
      _ ≤ R * (R * Real.log 2) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hr₀])
          (mul_nonneg hr₀.le h₂.le)
      _ = Real.log 2 * R^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs h₂.le

end Q484.Scales

