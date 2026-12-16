import Q484.TraceFull.AsymOriginal

namespace Q484.TraceComplex
open Q484.Quant Q484.Scales Q484.TraceFull NumberField Module Filter

/-- The archimedean allocation uses half the weight threshold and incurs
no rounding loss from a finite-place uniformizer. -/
theorem asymComplexBudget {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (e : ℕ) (C : ℝ) :
    ∀ᶠ i in atTop, ∀ (F : Type) [Field F] [NumberField F] (H w : ℝ),
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (m i : ℝ)^e →
      H ≤ (m i : ℝ) * smoothR (m i)^C → (D i : ℝ)^(-a) / 2 ≤ w →
      (upperQ a (m i) (D i) : ℝ) ≤ precision a (m i) (D i) / 3 ∧
      Real.logb 2 (finrank ℚ F : ℝ) +
        Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
        2 * upperQ a (m i) (D i) + ((auxU k (m i)^100 : ℕ) : ℝ) * H ≤
        w * (precision a (m i) (D i) / 3) := by
  filter_upwards [asymOriginalHalf h hk ha 2 e C, h.upper_envelope hk ha C,
    h.m_top.eventually (eventually_gt_atTop 0), h.D_top.eventually (eventually_gt_atTop 0)]
    with i cost env hm hd
  intro F _ _ H w hF hH hw
  constructor
  · have hq := upperQ_precision hm hd ha env.2.1
    linarith only [hq]
  · have hw0 : 0 ≤ w := le_trans (by positivity) hw
    refine (cost F H w hF hH hw).2.2.trans (mul_le_mul_of_nonneg_left (sub_le_self _ ?_) hw0)
    exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))

end Q484.TraceComplex
