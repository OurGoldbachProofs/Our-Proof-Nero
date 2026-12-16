import Q484.Scales.Absorption

namespace Q484.TraceNext
open Q484.Scales Filter

set_option maxHeartbeats 1200000

private theorem envelopeScaleLower {m D : ℕ → ℕ} (h : PaperScale m D)
    (E : ℝ) :
    ∀ᶠ i in atTop, 5 * smoothR (m i)^2 ≤ (m i : ℝ) * smoothR (m i)^E := by
  filter_upwards [h.absorb 0 5 0 (2-E) (show (0:ℝ) < 1 by norm_num),
    (h.D_m 1 (show (0:ℝ) < 1 by norm_num)).def (show (0:ℝ) < 1 by norm_num)]
    with i hs hd
  rw [Real.rpow_zero, mul_one, Real.rpow_one] at hs
  rw [one_mul, Real.rpow_one, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at hd
  have hr := smoothR_pos (m i)
  have ht := mul_le_mul_of_nonneg_right (hs.trans hd) (Real.rpow_pos_of_pos hr E).le
  rw [mul_assoc, ← Real.rpow_add hr, sub_add_cancel, Real.rpow_two] at ht
  exact ht

theorem envelopeScale {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    {a : ℝ} (ha : 0 < a) (E : ℝ) (klen : ℕ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let U := auxU k (m i)
      ∀ Q : ℝ, Q = (m i : ℝ) ∨ Q = precision a (m i) (D i) →
        let B := (2:ℝ)^(Q*R^E)
        max 4 (3*R) ≤ B ∧ (2:ℝ)^(5*U) ≤ B ∧ (U:ℝ)+1 ≤ B ∧ klen ≤ U ∧
        B^((2*klen+7)*(U+3)) ≤ (2:ℝ)^(Q*R^(E+2)) ∧
        B^((2*klen+7)*(U+3)) ≤ (2:ℝ)^(m i ^ 10) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [envelopeScaleLower h E, h.precision_square a (E+2),
    h.m_top.eventually (eventually_ge_atTop 1), h.D_top.eventually (eventually_ge_atTop 1),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop klen),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (1 / Real.log 2)),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (2 * (2*(klen:ℝ)+7))),
    (h.U_R k 1 (show (0:ℝ) < 1 by norm_num)).def (show (0:ℝ) < 1 by norm_num)]
    with i hlo hhi hm hd hklen hlog hwide hu
  intro R U Q hQ B
  have hr := smoothR_pos (m i)
  rw [one_mul, Real.rpow_one, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hr] at hu
  have hu' : (U:ℝ) ≤ R := hu
  have hw : 2 * (2*(klen:ℝ)+7) ≤ R := hwide
  have hr3 : 3 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) klen]
  have hr0 : 0 < R := hr
  have hd' : (1:ℝ) ≤ D i := by exact_mod_cast hd
  have hm' : (1:ℝ) ≤ m i := by exact_mod_cast hm
  have hp : (m i:ℝ) ≤ precision a (m i) (D i) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hd' (by positivity : 0 ≤ 2*a))
  have hq : (m i:ℝ) ≤ Q ∧ Q ≤ precision a (m i) (D i) := by
    rcases hQ with rfl | rfl
    · exact ⟨le_rfl, hp⟩
    · exact ⟨hp, le_rfl⟩
  have hq0 := (Nat.cast_nonneg (α := ℝ) (m i)).trans hq.1
  have hlow : 5 * R^2 ≤ Q*R^E :=
    hlo.trans (mul_le_mul_of_nonneg_right hq.1 (Real.rpow_pos_of_pos hr0 E).le)
  have hb : 3*R ≤ B := by
    have hlog' : 1 ≤ R * Real.log 2 := (div_le_iff₀ hl).mp hlog
    unfold B
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [hr3, mul_le_mul_of_nonneg_left hlow hl.le,
      mul_le_mul_of_nonneg_left hlog' hr0.le]
  have hn : (((2*klen+7)*(U+3):ℕ):ℝ) ≤ R^2 := by
    push_cast
    have hs := mul_le_mul (show 2*(klen:ℝ)+7 ≤ R/2 by linarith)
      (show (U:ℝ)+3 ≤ 2*R by linarith) (by positivity) (by positivity)
    linarith only [hs]
  have hpow : B^((2*klen+7)*(U+3)) ≤ (2:ℝ)^(Q*R^(E+2)) := by
    unfold B
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Real.rpow_add hr0, Real.rpow_two, ← mul_assoc Q]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  refine ⟨max_le (by linarith) hb, ?_, by linarith, hklen, hpow, hpow.trans ?_⟩
  · rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [hu', hr3, hlow, mul_le_mul_of_nonneg_left hr3 hr0.le]
  · rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right hq.2 (Real.rpow_pos_of_pos hr0 (E+2)).le).trans
      (hhi.trans (pow_le_pow_right₀ hm' (by norm_num)))

end Q484.TraceNext
