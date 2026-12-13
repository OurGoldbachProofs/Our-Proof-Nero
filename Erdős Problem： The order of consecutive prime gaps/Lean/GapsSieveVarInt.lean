import GapsSieveVarBase
open Filter MeasureTheory Set
open scoped Topology
namespace Gaps.Sieve
variable {s : ℝ}

theorem varIntegral (K : ℕ) (hs : 0 < s) :
    varA K * (∫ t in (0:ℝ)..s, varG K t) = Real.log (1 + varA K * s) := by
  rw [← intervalIntegral.integral_const_mul]
  have h := (varG_continuousOn K s).intervalIntegrable_of_Icc (μ := volume) hs.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (1 + varA K * t))
    _ (h.const_mul (varA K))]
  · simp
  intro x hx
  rw [uIcc_of_le hs.le] at hx
  have hp := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (varA_nonneg K) hx.1)
  simpa [varG, div_eq_mul_inv] using
    ((((hasDerivAt_id' x).const_mul (varA K)).const_add 1).log hp.ne')

theorem varSquare (K : ℕ) (hs : 0 < s) :
    (∫ t in (0:ℝ)..s, varG K t ^ 2) = s / (1 + varA K * s) := by
  have h : IntervalIntegrable (fun t => varG K t ^ 2) volume 0 s := ((varG_continuousOn K s).pow 2).intervalIntegrable_of_Icc (μ := volume) hs.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t / (1 + varA K * t)) _ h]
  · simp
  intro x hx
  rw [uIcc_of_le hs.le] at hx
  have hp := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (varA_nonneg K) hx.1)
  convert (hasDerivAt_id' x).div (((hasDerivAt_id' x).const_mul (varA K)).const_add 1) hp.ne' using 1
  unfold varG
  rw [div_pow]
  ring

private theorem varLog : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem varGrow : Tendsto varA atTop atTop :=
  ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (show (0:ℝ) < 66 by norm_num)).atTop_mul_atTop₀ varLog

private theorem varScale (hs : 0 < s) :
    Tendsto (fun K : ℕ => Real.log (1 + varA K * s) / Real.log K) atTop (𝓝 1) := by
  have h : Tendsto (fun K : ℕ => Real.log (Real.log K) / Real.log K) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp varLog
  have h' : Tendsto (fun K : ℕ => 66*s + ((K:ℝ)*Real.log K)⁻¹) atTop (𝓝 (66*s)) := by
    simpa using (tendsto_const_nhds (x := 66*s)).add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_atTop₀ varLog).inv_tendsto_atTop
  have h'' := ((h'.log (by positivity)).mul varLog.inv_tendsto_atTop)
  have lim := ((tendsto_const_nhds (x := (1:ℝ))).add h).add h''
  simp only [mul_zero, add_zero] at lim
  apply lim.congr'
  filter_upwards [varLog.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0:ℕ)] with K hk hK
  have e : 1 + varA K * s =
      ((K:ℝ) * Real.log K) * (66*s + ((K:ℝ)*Real.log K)⁻¹) := by
    unfold varA
    rw [mul_add, mul_inv_cancel₀ (by positivity)]
    ring
  simp only [Pi.inv_apply]
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hk.ne']
  field_simp
theorem varInt1 (hs : 0 < s) :
    Tendsto (fun K : ℕ => varA K / Real.log K * (∫ t in (0:ℝ)..s, varG K t)) atTop (𝓝 1) := by
  apply (varScale hs).congr
  intro K
  rw [← varIntegral K hs]
  ring

theorem varInt2 (hs : 0 < s) :
    Tendsto (fun K : ℕ => varA K * (∫ t in (0:ℝ)..s, varG K t ^ 2)) atTop (𝓝 1) := by
  have h := (tendsto_atTop_add_const_left atTop (1:ℝ) (varGrow.atTop_mul_const hs)).inv_tendsto_atTop
  have lim := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at lim
  apply lim.congr
  intro K
  simp only [Pi.inv_apply, varSquare K hs]
  have hp := varA_nonneg K
  field_simp
  ring
theorem varInt3 (hs : 0 < s) :
    Tendsto (fun K : ℕ => (K:ℝ) * varA K * (∫ t in (0:ℝ)..s, t * varG K t ^ 2))
      atTop (𝓝 (1/66)) := by
  have lim := ((varInt1 hs).sub ((varInt2 hs).mul varLog.inv_tendsto_atTop)).div_const 66
  simp only [mul_zero, sub_zero] at lim
  apply lim.congr'
  filter_upwards [varLog.eventually (eventually_gt_atTop 0)] with K hk
  have h : varA K * (∫ t in (0:ℝ)..s, t * varG K t ^ 2) =
      (∫ t in (0:ℝ)..s, varG K t) - (∫ t in (0:ℝ)..s, varG K t ^ 2) := by
    have int : IntervalIntegrable (fun t => varG K t ^ 2) volume 0 s := ((varG_continuousOn K s).pow 2).intervalIntegrable_of_Icc hs.le
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((varG_continuousOn K s).intervalIntegrable_of_Icc hs.le)
        int]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.le] at ht
    have hp := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (varA_nonneg K) ht.1)
    simp only [varG]
    field_simp
    ring
  rw [mul_assoc (K:ℝ), h]
  simp only [varA, Pi.inv_apply]
  field_simp

theorem varInt4 (hs : 0 < s) :
    Tendsto (fun K : ℕ => (K:ℝ) * varA K * (∫ t in (0:ℝ)..s, t ^ 2 * varG K t ^ 2))
      atTop (𝓝 0) := by
  have lim : Tendsto (fun K : ℕ => (s / 66) / Real.log K) atTop (𝓝 0) :=
    varLog.const_div_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards with K
    exact mul_nonneg (mul_nonneg (by positivity) (varA_nonneg K))
      (intervalIntegral.integral_nonneg_of_forall hs.le (fun _ => by positivity))
  filter_upwards [varLog.eventually (eventually_gt_atTop 0),eventually_gt_atTop (0:ℕ)] with K hk hK
  have ha : 0 < varA K := by unfold varA; positivity
  have bound : (∫ t in (0:ℝ)..s, t ^ 2 * varG K t ^ 2) ≤
      ∫ _ in (0:ℝ)..s, 1 / varA K ^ 2 := by
    apply intervalIntegral.integral_mono_on hs.le
      (((continuousOn_id.pow 2).mul ((varG_continuousOn K s).pow 2)).intervalIntegrable_of_Icc hs.le)
      intervalIntegrable_const
    intro x hx
    have hp := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ha.le hx.1)
    rw [← mul_pow, show (1:ℝ) / varA K ^ 2 = (1 / varA K) ^ 2 by rw [div_pow,one_pow]]
    unfold varG
    apply pow_le_pow_left₀ (mul_nonneg hx.1 (div_nonneg zero_le_one hp.le))
    rw [← mul_div_assoc, div_le_div_iff₀ hp ha]
    linarith
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at bound
  apply le_trans (mul_le_mul_of_nonneg_left bound (by positivity))
  unfold varA
  field_simp
  <;> linarith

#print axioms varInt1
#print axioms varInt2
#print axioms varInt3
#print axioms varInt4
end Gaps.Sieve
