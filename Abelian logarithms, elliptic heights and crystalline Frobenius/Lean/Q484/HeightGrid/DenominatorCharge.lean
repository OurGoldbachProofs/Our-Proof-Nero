import Q484.HeightGrid.DenominatorOrder
import Q484.Stopping.NodeDiscr

namespace Q484.HeightGrid
open Q484.Scales Q484.Division Q484.Stopping Filter Module

theorem jetDenominator_charge {m D : ℕ → ℕ} (s : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℝ) (hC : 40 ≤ C)
    (base c b e E : ℕ) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let W := (m i : ℝ) * smoothR (m i)^C
      let q := upperQ a (m i) (D i)
      let cap := 2^U
      ∀ (F : Type) [Field F] [NumberField F], ∀ N cut degree t : ℕ, ∀ charge : ℝ,
        N ≤ (m i)^e → (cut : ℝ) ≤ W → (degree : ℝ) ≤ W → (t : ℝ) ≤ (U : ℝ)^100 →
        (finrank ℚ F : ℝ) + rootDiscr F ≤ A * (m i : ℝ)^E → 3 * (q : ℝ) ≤ charge →
        base ≤ cap ∧ N ≤ cap ∧ (c+1)*cut ≤ cap ∧ jetOrder (m i) ≤ cap ∧ b ≤ cap ∧
        Real.logb 2 (finrank ℚ F : ℝ) +
          Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) ≤ charge / 3 ∧
        (q : ℝ) ≤ charge / 3 ∧
        (t : ℝ) * (jetLength c cut degree (jetOrder (m i)) * Real.logb 2 (cap : ℝ)) ≤ charge / 3 := by
  filter_upwards [jetLength_actual s hk c C hC, s.upper_envelope hk ha (C+1),
    s.m_top.eventually (grid_size hk e), s.m_top.eventually (grid_size hk 1),
    s.m_top.eventually (eventually_ge_atTop (max base b)),
    s.m_top.eventually (eventually_gt_atTop 0),
    s.threshold (show 0 < a/2 by linarith) (2 * (|Real.log A| + E) / Real.log 2)]
    with i hl henv hn hm hfix hpos hfield
  intro U W q cap F _ _ N cut degree t charge hNe hc hd ht hF hq
  obtain ⟨hlen,hcut,hjet⟩ := hl cut degree hc hd
  obtain ⟨_,_,_,_,hgrid,_⟩ := henv
  rw [pow_one] at hm
  have hq' : (q : ℝ) ≤ charge / 3 := by linarith only [hq]
  have hlow : (m i : ℝ) * (D i : ℝ)^(a/2) ≤ (q : ℝ) := Nat.le_ceil _
  refine ⟨(max_le_iff.mp hfix).1.trans hm, hNe.trans hn, hcut, hjet,
    (max_le_iff.mp hfix).2.trans hm,
    (node_discr_budget F hA hpos hF hfield).trans (hlow.trans hq'), hq', ?_⟩
  have hcap : Real.logb 2 (cap : ℝ) = (U : ℝ) := by
    unfold cap
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      show Real.logb 2 2 = 1 by exact div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
      mul_one]
  rw [hcap]
  refine le_trans ?_ (hgrid.trans (hlow.trans hq'))
  let B := (m i : ℝ) * smoothR (m i)^(C+1)
  have hB : 0 ≤ B := (Nat.cast_nonneg _).trans hlen
  refine (mul_le_mul ht (mul_le_mul_of_nonneg_right hlen (Nat.cast_nonneg U))
    (by positivity) (by positivity)).trans ?_
  change (U : ℝ)^100 * (B * U) ≤ 5 * (U : ℝ)^101 * B
  rw [show (101:ℕ) = 100 + 1 by decide, pow_succ (U : ℝ) 100,
    mul_assoc (5:ℝ) ((U : ℝ)^100 * U) B, mul_assoc ((U : ℝ)^100) U B, mul_comm (U : ℝ) B]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

end Q484.HeightGrid
