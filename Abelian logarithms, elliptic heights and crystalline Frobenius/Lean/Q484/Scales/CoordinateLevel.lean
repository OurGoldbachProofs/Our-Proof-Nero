import Q484.Scales.PhysicalLimit

namespace Q484.Scales
open Filter

theorem PaperScale.coordinate_level {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let M := (m i:ℝ) * smoothR (m i)^C
      let Z := ⌈M⌉₊
      1024 ≤ U ∧ U^400 ≤ Z ∧
      ((Z * U^6 : ℕ):ℝ) ≤ (m i:ℝ) * smoothR (m i)^(C+1) ∧
      ∀ (p : ℕ) (b B : ℝ), p ≤ 2^U → b ≤ (2:ℝ)^M → B ≤ (2:ℝ)^M →
        (p:ℝ)*b ≤ 2^(2*Z) ∧ B ≤ (2:ℝ)^Z := by
  filter_upwards [h.physical_limit hk, (h.U_R k ((6:ℕ):ℝ) zero_lt_one).def
    (show (0:ℝ) < 1/2 by norm_num),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i hi hr hR
  intro U M Z
  have hu : 1024 ≤ U := hi.1
  have hu' : 0 < U := by omega
  have hR' : 1 ≤ smoothR (m i) := hR
  have hm : m i ≤ Z := Nat.cast_le.mp
    ((le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hR' hC)).trans
      (Nat.le_ceil M))
  have hZ : U^400 ≤ Z := (Nat.pow_le_pow_right hu' (by decide : 400 ≤ 500)).trans
    (hi.2.1.trans hm)
  have hU : U ≤ Z := by simpa only [pow_one] using
    (Nat.pow_le_pow_right hu' (by decide : 1 ≤ 400)).trans hZ
  have hM : 1 ≤ M := by
    have hmi : 1 ≤ m i := (one_le_pow₀ hu').trans hi.2.1
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hmi) (Real.one_le_rpow hR' hC)
  refine ⟨hu, hZ, ?_, ?_⟩
  · have hr' : (U:ℝ)^6 ≤ 1/2 * smoothR (m i) := by
      rw [Real.rpow_one, Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), abs_of_pos (smoothR_pos _)] at hr
      exact hr
    have hz : (Z:ℝ) ≤ 2*M := by
      have hc : (Z:ℝ) < M + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    rw [Nat.cast_mul, Nat.cast_pow, Real.rpow_add (smoothR_pos _), Real.rpow_one]
    refine (mul_le_mul hz hr' (by positivity) (by linarith)).trans_eq ?_
    unfold M
    ring
  · intro p b B hp hb hB
    have he : (2:ℝ)^M ≤ 2^Z := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil M)
    have hp' : (p:ℝ) ≤ 2^Z := by exact_mod_cast hp.trans (Nat.pow_le_pow_right (by decide) hU)
    rw [two_mul, pow_add]
    exact ⟨(mul_le_mul_of_nonneg_left (hb.trans he) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hp' (by positivity)), hB.trans he⟩

end Q484.Scales
