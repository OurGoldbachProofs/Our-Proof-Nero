import Q484.TraceFull.AsymCharge

namespace Q484.TraceComplex
open Q484.Scales Q484.Tensor Q484.Quant Q484.TraceFull Filter

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- Complex alternative, lines 4723–4735. The model error includes the
multiplier, the tensor-power telescoping factor and all embeddings. -/
theorem complexChargeExplicit {u W H rows P : ℝ} {t q f : ℕ}
    (hu : 8 ≤ u) (ht : (t : ℝ) = u^100)
    (hW : 0 ≤ W) (hh : H ≤ W)
    (hq : 8 * (W + W*u^100 + u^350) ≤ (q : ℝ))
    (hbig : 8 * u^390 ≤ (q : ℝ)) (hf : (f : ℝ) ≤ (2 : ℝ)^u)
    (hr0 : 0 ≤ rows) (hr : rows ≤ (2 : ℝ)^(u^110))
    (hqScale : (q : ℝ) ≤ P/3) :
    f * (rows * ((2 : ℝ)^(-P/2) * t * (1 + (2 : ℝ)^H)^t)) ≤
      (2 : ℝ)^(-(u^390)) := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have charge := chargeExplicit hu ht hW hh hq hbig hf hr0 hr
    (z := 0) (dim := 1) le_rfl zero_le_one (Real.one_le_rpow (by norm_num) (by positivity))
  simp only [mul_zero, zero_mul, zero_add, one_mul] at charge
  have ht' : (t : ℝ) ≤ (2 : ℝ)^(t : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
  have loss : (2 : ℝ)^(-P/2) * t ≤ (2 : ℝ)^(-(q : ℤ)) := by
    refine (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ (2 : ℝ)^(-P/2))).trans ?_
    have h2 : (0:ℝ) < 2 := by norm_num
    rw [← Real.rpow_add h2, zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg h2.le]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [ht, hqScale, hbig, pow_le_pow_right₀ hu1 (by decide : 100 ≤ 390)]
  refine le_trans ?_ charge
  calc
    _ ≤ f * (rows * ((2 : ℝ)^(-(q : ℤ)) * (1 + (2 : ℝ)^H)^t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right loss (by positivity)) hr0) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem asymComplexCharge {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (c : ℝ) (e : ℕ) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let u := (U : ℝ)
      let q := upperQ α (m i) (D i)
      let t := U^100
      ∀ (bits width f : ℕ) (H P : ℝ),
        bits ≤ U → width ≤ 2^U → f ≤ m i ^ e → H ≤ (m i : ℝ) * smoothR (m i)^c →
        (q : ℝ) ≤ P/3 →
        f * (Real.sqrt (Fintype.card (StationStreams bits width t)) *
          ((2 : ℝ)^(-P/2) * t * (1 + (2 : ℝ)^H)^t)) ≤ (2 : ℝ)^(-(u^390)) := by
  filter_upwards [h.upper_envelope hk ha c, h.m_top.eventually (grid_size hk e),
    h.absorb k 8 (↑(390 : ℕ)) 0 (show 0 < α/2 by positivity),
    h.m_top.eventually (eventually_ge_atTop 1), h.D_top.eventually (eventually_gt_atTop 0)]
    with i env hgrid h390 hm hd
  intro U u q t bits width f H P hb hw hf hH hqScale
  obtain ⟨hu, h12, _, _, _, hq⟩ := env
  change 8 ≤ u at hu
  have hU : 8 ≤ U := by exact_mod_cast (show (8 : ℝ) ≤ (U : ℝ) from hu)
  have hm1 : 1 ≤ (m i : ℝ) := by exact_mod_cast hm
  simp only [Real.rpow_natCast, Real.rpow_zero, mul_one] at h390
  have hbig : 8 * u^390 ≤ (q : ℝ) :=
    h390.trans ((le_mul_of_one_le_left (by linarith only [h12] :
      0 ≤ (D i : ℝ)^(α/2)) hm1).trans (upperQ_bounds (by omega : 0 < m i) hd h12).1)
  have hfc : (f : ℝ) ≤ (2 : ℝ)^(U : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hf.trans hgrid
  exact complexChargeExplicit hu (t := t) (by unfold t u; rw [Nat.cast_pow])
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (smoothR_pos _).le _))
    hH hq hbig hfc (Real.sqrt_nonneg _) (station_original_card hU hb hw) hqScale

end Q484.TraceComplex
