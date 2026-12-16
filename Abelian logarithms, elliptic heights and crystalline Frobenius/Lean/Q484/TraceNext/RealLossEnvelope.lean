import Q484.TraceNext.RealLoss
import Q484.TraceNext.EnvelopeScale

namespace Q484.TraceNext
open Q484.Scales Q484.TraceFull Filter Asymptotics

set_option maxHeartbeats 1200000

theorem realEnvelopeScale {m : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto m atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (m i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (m i : ℝ))) {k : ℕ} (hk : 0 < k)
    {a : ℝ} (ha : 0 < a) (E : ℝ) (klen : ℕ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let U := auxU k (m i)
      ∀ Q : ℝ, Q = (m i : ℝ) ∨ Q = ((m i:ℝ) * D i^(2*a)) →
        let B := (2:ℝ)^(Q*R^E)
        max 4 (3*R) ≤ B ∧ (2:ℝ)^(5*U) ≤ B ∧ (U:ℝ)+1 ≤ B ∧ klen ≤ U ∧
        B^((2*klen+7)*(U+3)) ≤ (2:ℝ)^(Q*R^(E+2)) ∧
        B^((2*klen+7)*(U+3)) ≤ (2:ℝ)^(m i ^ 10) := by
  have h := floor_scale hm hd hr hl
  filter_upwards [envelopeScale h hk ha E klen, realLossSquare hm hd hr hl ha (E+2),
    h.m_top.eventually (eventually_ge_atTop 1), hd.eventually (eventually_ge_atTop 1),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop klen),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (2 * (2*(klen:ℝ)+7))),
    (h.U_R k 1 (show (0:ℝ) < 1 by norm_num)).def (show (0:ℝ) < 1 by norm_num)]
    with i hlo hhi hm hd hklen hwide hu
  intro R U Q hQ B
  have hr := smoothR_pos (m i)
  rw [one_mul, Real.rpow_one, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hr] at hu
  have hu' : (U:ℝ) ≤ R := hu
  have hw : 2 * (2*(klen:ℝ)+7) ≤ R := hwide
  have hr3 : 3 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) klen]
  have hr0 : 0 < R := hr
  have hd' : (1:ℝ) ≤ D i := hd
  have hm' : (1:ℝ) ≤ m i := by exact_mod_cast hm
  have hp : (m i:ℝ) ≤ ((m i:ℝ) * D i^(2*a)) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hd' (by positivity : 0 ≤ 2*a))
  have hq : (m i:ℝ) ≤ Q ∧ Q ≤ ((m i:ℝ) * D i^(2*a)) := by
    rcases hQ with rfl | rfl
    · exact ⟨le_rfl, hp⟩
    · exact ⟨hp, le_rfl⟩
  have hq0 := (Nat.cast_nonneg (α := ℝ) (m i)).trans hq.1
  have lo := hlo (m i:ℝ) (Or.inl rfl)
  have hb : (2:ℝ)^((m i:ℝ)*R^E) ≤ B :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hq.1 (Real.rpow_pos_of_pos hr0 E).le)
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
  refine ⟨lo.1.trans hb, lo.2.1.trans hb, lo.2.2.1.trans hb, hklen, hpow, hpow.trans ?_⟩
  · rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right hq.2 (Real.rpow_pos_of_pos hr0 (E+2)).le).trans
      (hhi.trans (pow_le_pow_right₀ hm' (by norm_num)))

end Q484.TraceNext

