import Q484.Spectral.Step

namespace Q484.Spectral

open Real

/- Lines 4815–4819 and 5224–5229. Factor out the exponential of the
   main wire bound, even if the actual main value is smaller. -/
theorem selectorPositive {a U ℓ main corr sumValue bound : ℝ}
    (ha : 0 < a) (hm : main ≤ bound)
    (hc : corr ≤ bound - 350 * ℓ * (log U / log 2))
    (hs : exp (sumValue * log 2 / a) ≤
      exp (main * log 2 / a) + exp (corr * log 2 / a)) :
    sumValue - bound ≤ a * (log (1 + exp (-350 * ℓ * log U / a)) / log 2) := by
  have ht : 0 < log 2 := Real.log_pos (by norm_num)
  rw [← mul_div_assoc, le_div_iff₀ ht, mul_comm a, ← div_le_iff₀ ha,
    Real.le_log_iff_exp_le (by positivity)]
  rw [sub_mul, sub_div, Real.exp_sub, div_le_iff₀ (Real.exp_pos _),
    add_mul, one_mul, ← Real.exp_add]
  refine hs.trans (add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_))
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm ht.le) ha.le
  · rw [← add_div]
    apply div_le_div_of_nonneg_right _ ha.le
    refine (mul_le_mul_of_nonneg_right hc ht.le).trans_eq ?_
    field_simp
    ring

/- Lines 4840–4857 and 5220–5230. c and h denote the two binary
   logarithms of the index sizes. At zero scale use the max rule. -/
set_option maxRecDepth 4096 in
theorem selectorStep {a U ℓ u c h main corr sumValue : ℝ}
    (hU : 4 ≤ U) (hl : (U ^ 4)⁻¹ ≤ ℓ) (hu : u ≤ ℓ)
    (hd : ℓ - u ≤ 2 * (U ^ 20)⁻¹) (hc : c ≤ U)
    (ha : 0 ≤ a) (hscale : a ≤ 2 * ℓ)
    (hm : main ≤ u * c + ℓ * h)
    (hr : corr ≤ ℓ * (1 + c + h - 500 * (log U / log 2)) + 2 * (U ^ 20)⁻¹ * c)
    (hs : 0 < a → exp (sumValue * log 2 / a) ≤
      exp (main * log 2 / a) + exp (corr * log 2 / a))
    (hz : a = 0 → sumValue ≤ max main corr) :
    sumValue ≤ u * c + ℓ * h + ℓ * (U ^ 100)⁻¹ := by
  have hp : 1 ≤ U := by linarith
  have hn : 0 ≤ ℓ := by linarith only [ha, hscale]
  have hg := hr.trans (correctionSavingAtStations (by linarith : 2 ≤ U) hl hu hd hc)
  rw [add_comm (u * c + ℓ * h), ← sub_le_iff_le_add]
  rcases ha.eq_or_lt with he | he
  · have ht : 0 ≤ log U := Real.log_nonneg hp
    have hb : 0 < log 2 := Real.log_pos (by norm_num)
    have hr' := hg.trans (sub_le_self _ (by positivity))
    exact (sub_nonpos.mpr ((hz he.symm).trans (max_le hm hr'))).trans (by positivity)
  · exact (selectorPositive he hm hg (hs he)).trans
      ((selectorExcess hp he hscale).trans (selectorSavings hU hn))

end Q484.Spectral
