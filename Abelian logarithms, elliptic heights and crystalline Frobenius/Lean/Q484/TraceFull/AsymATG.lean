import Q484.Quant.DiscTolerance
import Q484.Quant.DiscOverhead

namespace Q484.TraceFull
open Q484.Quant Q484.Criterion Q484.Scales Q484.MovingCompare Q484.Spectral Filter Real

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

structure ATGBudget (m q bits width t r deg : ℕ) (T : Type) [Fintype T]
    (value diam delta γ tol Dhalf overhead : ℝ) : Prop where
  hq : 0 < q
  hD : 0 < Dhalf
  hq' : m * Dhalf ≤ q
  htol : tol < 1
  hsmall : (3 / log 2) * tol + Dhalf⁻¹ < 1
  size : 0 ≤ value + diam * (log (Fintype.card (ChainEntries bits width t)) / log 2)
  small : ((3 / log 2) * tol + Dhalf⁻¹) *
    (value + diam * (log (Fintype.card (ChainEntries bits width t)) / log 2)) ≤ 1
  ho : diam * (log (Fintype.card (PairedIndex r deg T)) / log 2) ≤ overhead
  budget : 1 + delta * (log 3 / log 2) + overhead < (t : ℝ) * γ / 2

private theorem pairedLarge {U r deg : ℕ} {T : Type} [Fintype T] [Nonempty T]
    (hu : 110 ≤ U) (hr : r ≤ 2^U) (hd : deg ≤ U^104)
    (ht : Fintype.card T ≤ 2^(U^2)) {diam : ℝ} (h0 : 0 ≤ diam) (h1 : diam ≤ U) :
    diam * (log (Fintype.card (PairedIndex r deg T)) / log 2) ≤ (U : ℝ)^4 := by
  have hs : U ≤ U^2 := by nlinarith
  have hr' : 2^U ≤ (2:ℕ)^(U^2) := Nat.pow_le_pow_right (by decide) hs
  have hm : 2 ≤ (2:ℕ)^(U^2) := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ U^2 by omega)
  have h := paired_card_polynomial (p := 1) (q := 104) (e := 1) hm
    (by simpa using hr.trans hr')
    (hd.trans (Nat.pow_le_pow_left ((Nat.lt_two_pow_self (n := U)).le.trans hr') 104))
    (T := T) (r := r) (by simpa using ht)
  have hc : Fintype.card (PairedIndex r deg T) ≤ 2^(U^3) := by
    rw [← pow_mul] at h
    refine h.trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [show U^3 = U^2 * U by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hp : 0 < (Fintype.card (PairedIndex r deg T) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hl := Real.log_le_log hp (show (Fintype.card (PairedIndex r deg T) : ℝ) ≤
    (2 : ℝ)^(U^3) by exact_mod_cast hc)
  rw [Real.log_pow, Nat.cast_pow] at hl
  have hb := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hl
  exact (mul_le_mul_of_nonneg_left hb h0).trans
    ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring))

private theorem largeSaving {U delta : ℝ} (hu : 8 ≤ U) (hd : delta ≤ U) :
    1 + delta * (log 3 / log 2) + U^4 <
      U^100 * ((sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2) / 2 := by
  have h1 : 1 ≤ U := by linarith
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hr : log 3 / log 2 ≤ 2 := by
    apply (div_le_iff₀ h2).mpr
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2^2)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hl := mul_le_mul hd hr (div_nonneg (Real.log_nonneg (by norm_num)) h2.le)
    (zero_le_one.trans h1)
  apply lt_of_lt_of_le _ (pathSaving U (U^100) _ h1 le_rfl rfl)
  have h4 : 64 * U^4 ≤ U^60 := by
    calc
      _ ≤ U^2 * U^4 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = U^(2+4 : ℕ) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have hle : U ≤ U^4 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 4 by decide)
  linarith only [h4, hl, hu, hle]

/-- Uniform two-error budgets for the larger radix and index set of the
explicit rounding construction, manuscript lines 4900–4927. -/
theorem eventuallyATG {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let u := (U : ℝ)
      let γ := (sqrt (1 + 4 * ((u^20)⁻¹)^2) - 1) / 2
      ∀ (bits width r deg : ℕ) (T : Type) [Fintype T] [Nonempty T] (value diam delta : ℝ),
        0 < width → 3 * (bits : ℝ) + 2 * (log width / log 2) ≤ 2 * u →
        r ≤ 2^U → deg ≤ U^104 → Fintype.card T ≤ 2^(U^2) →
        0 ≤ value → value ≤ 10 * ((U^100 : ℕ) : ℝ) * u →
        0 ≤ diam → diam ≤ 3 → delta ≤ 3 →
        ATGBudget (m i) (upperQ a (m i) (D i)) bits width (U^100) r deg T
          value diam delta γ ((2:ℝ)^(-(u^350))) (4*u^102) (u^4) := by
  filter_upwards [moving_cost_profile h hk ha 0, h.m_top.eventually (grid_size hk 1),
    h.m_top.eventually (eventually_ge_atTop (2^110))] with i cost hs hm
  intro U u γ bits width r deg T _ _ value diam delta hw he hr hd ht hv hv' h0 hdiam h2
  have hu : 110 ≤ U := by
    rw [pow_one] at hs
    by_contra! hlt
    exact (Nat.pow_lt_pow_right (show 1 < 2 by decide) hlt).not_ge (hm.trans hs)
  have h8 : 110 ≤ u := by unfold u; exact_mod_cast hu

  have hup : 0 < u := by linarith
  have hh : (m i : ℝ) ≤ (m i : ℝ) * smoothR (m i)^(0:ℝ) := by simp
  refine ⟨cost.hq, cost.hA, cost.hbig _ hh, cost.htol, cost.hsmall, ?_, ?_,
    pairedLarge hu hr hd ht h0 (hdiam.trans (by change (3:ℝ) ≤ u; linarith)), ?_⟩
  · rw [log_chainEntries _ _ _ hw]
    have hl := Real.log_nonneg (show (1:ℝ) ≤ width by exact_mod_cast (show 1 ≤ width from hw))
    have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
    positivity
  · apply cost.hfinal
    rw [log_chainEntries _ _ _ hw]
    have hl := Real.log_nonneg (show (1:ℝ) ≤ width by exact_mod_cast (show 1 ≤ width from hw))
    have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have ht' : ((U^100 : ℕ) : ℝ) ≤ u^100 := by unfold u; rw [Nat.cast_pow]
    calc
      _ ≤ 10 * u^100 * u + 3 * (u^100 * (2*u)) := by
        refine add_le_add (hv'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' (by norm_num)) hup.le)) ?_
        exact mul_le_mul hdiam (mul_le_mul ht' he (by positivity) (by positivity))
          (by positivity) (by norm_num)
      _ = 16 * u^101 := by ring
      _ ≤ u * u^101 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = u^102 := by rw [mul_comm, ← pow_succ]
  · rw [Nat.cast_pow]
    exact largeSaving (show 8 ≤ u by linarith) (h2.trans (by linarith))

end Q484.TraceFull




