import Q484.HeightGrid.DenominatorActual

namespace Q484.HeightGrid
open Q484.Scales Filter

theorem jetDenominator_order {m D : ℕ → ℕ} (s : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℝ) (hC : 40 ≤ C)
    (base c b e : ℕ) (hb : 0 < base) (hf : 0 < b) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let W := (m i : ℝ) * smoothR (m i)^C
      let q := upperQ a (m i) (D i)
      ∀ N cut degree t : ℕ, ∀ fieldCost discCost : ℝ,
        0 < N → N ≤ (m i)^e → (cut : ℝ) ≤ W → (degree : ℝ) ≤ W →
        fieldCost ≤ W → discCost ≤ W → (t : ℝ) ≤ (U : ℝ)^100 →
        fieldCost + discCost + q +
          t * Real.logb 2 ((jetDenominator base N c cut degree (jetOrder (m i)) * b : ℕ) : ℝ) + q ≤
          (D i : ℝ)^(-a) * 2 * (precision a (m i) (D i) / 3) := by
  filter_upwards [jetLength_actual s hk c C hC, jetDenominator_scaled s hk ha (C+1),
    s.m_top.eventually (grid_size hk e), s.m_top.eventually (grid_size hk 1),
    s.m_top.eventually (eventually_ge_atTop (max base b)),
    (smooth_top.comp s.m_top).eventually (eventually_ge_atTop 1)]
    with i hl hs hn hm hfix hr
  intro U W q N cut degree t fc dc hN hNe hc hd hfc hdc ht
  obtain ⟨hlen,hcut,hjet⟩ := hl cut degree hc hd
  rw [pow_one] at hm
  have hw : W ≤ (m i : ℝ) * smoothR (m i)^(C+1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by linarith))
      (Nat.cast_nonneg _)
  refine hs base N c cut degree (jetOrder (m i)) b (2^U) t fc dc hb hN hf
    ((max_le_iff.mp hfix).1.trans hm) (hNe.trans hn) hcut hjet
    ((max_le_iff.mp hfix).2.trans hm) (hfc.trans hw) (hdc.trans hw) ht hlen ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    show Real.logb 2 2 = 1 by exact div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
    mul_one]

end Q484.HeightGrid
