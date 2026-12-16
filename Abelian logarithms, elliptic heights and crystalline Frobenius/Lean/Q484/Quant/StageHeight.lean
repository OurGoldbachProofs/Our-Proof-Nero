import Q484.Quant.Levels

namespace Q484.Quant
open Filter Topology

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
  {r u : ℕ} {E : ℝ} {z : ι → K}

namespace QuantitativeInput

variable (x : QuantitativeInput r u E z)
  (hk : 1 ≤ ((Fintype.card ι * r : ℕ) : ℝ)) {A : ℝ} (hA : 1 ≤ A)
  (y : ℕ → ℕ → ℝ) (h0 : ∀ n, y n 0 = A * Real.log (coeffHeight (x.f n)))
  (step : ∀ n j, 1 ≤ j → j < u → y n j = (y n (j - 1)) ^
    (((1 + x.θ) * ((Fintype.card ι * r : ℕ) : ℝ) + x.ε) * ((u - j : ℕ) : ℝ)))

include hA h0 in
theorem initial_height (n : ℕ) :
    Real.log (coeffHeight (x.f n)) = y n 0 / A := by
  rw [h0, eq_div_iff (zero_lt_one.trans_le hA).ne', mul_comm]

include hk hA h0 step in
theorem stage_height (j : ℕ) (hj : j < u) :
    Tendsto (fun n => y n j) atTop atTop ∧
    ∀ᶠ n in atTop, Real.log (coeffHeight (x.f n)) ≤ y n j / A := by
  have hlog : Tendsto (fun n => Real.log (coeffHeight (x.f n))) atTop atTop :=
    Real.tendsto_log_atTop.comp x.hH
  have hc : 1 ≤ (1 + x.θ) * ((Fintype.card ι * r : ℕ) : ℝ) + x.ε :=
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right x.ht.le) hk).trans
      (le_add_of_nonneg_right x.he.le)
  have hm : ∀ᶠ n in atTop, Real.log (coeffHeight (x.f n)) ≤ y n j ∧ y n 0 ≤ y n j := by
    filter_upwards [hlog.eventually (eventually_ge_atTop 1)] with n hn
    have hy : Real.log (coeffHeight (x.f n)) ≤ y n 0 := by
      rw [h0]
      exact le_mul_of_one_le_left (zero_le_one.trans hn) hA
    have aux (i : ℕ) (hi : i < u) : y n 0 ≤ y n i := by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        have hprev := ih (by omega)
        have hcast : (1:ℝ) ≤ ((u - (i+1) : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ u - (i+1) by omega)
        rw [step n (i+1) (by omega) hi, Nat.add_sub_cancel]
        refine hprev.trans ?_
        simpa using Real.rpow_le_rpow_of_exponent_le (hn.trans (hy.trans hprev))
          (one_le_mul_of_one_le_of_one_le hc hcast)
    exact ⟨hy.trans (aux j hj), aux j hj⟩
  refine ⟨tendsto_atTop_mono' atTop (hm.mono fun _ h => h.1) hlog, ?_⟩
  filter_upwards [hm] with n hn
  rw [x.initial_height hA y h0 n]
  exact div_le_div_of_nonneg_right hn.2 (zero_le_one.trans hA)

include hk hA h0 step in
theorem previous_height (j : ℕ) (hj0 : 1 ≤ j) (hj : j < u)
    {β L : ℝ} (hb : 0 < β) (hl : 0 < L)
    (hgap : 1 / (((1 + x.θ) * ((Fintype.card ι * r : ℕ) : ℝ) + x.ε) *
      ((u - j : ℕ) : ℝ)) < β) :
    Tendsto (fun n => y n (j - 1) / Real.log (stageD β L (y n j))) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.log (coeffHeight (x.f n)) / Real.log (stageD β L (y n j)))
      atTop (𝓝 0) := by
  obtain ⟨hp,hu⟩ := x.stage_height hk hA y h0 step (j-1) (by omega)
  have hcast : (0:ℝ) < ((u - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < u-j by omega)
  have ht := x.ht
  have he := x.he
  have hprev : Tendsto (fun n => y n (j-1) / Real.log (stageD β L (y n j)))
      atTop (𝓝 0) := by
    refine ((previous_stage_limit hb hl (by positivity) hgap).comp hp).congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply, step n j hj0 hj]
  refine ⟨hprev, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprev ?_ ?_⟩
  · filter_upwards [(x.stage_height hk hA y h0 step j hj).1.eventually (eventually_ge_atTop 1),
      (Real.tendsto_log_atTop.comp x.hH).eventually (eventually_ge_atTop 0)] with n hy hn
    exact div_nonneg hn (Real.log_nonneg (Real.one_le_rpow hy
      (div_nonneg (Nat.cast_nonneg _) hl.le)))
  · filter_upwards [(x.stage_height hk hA y h0 step j hj).1.eventually (eventually_ge_atTop 1),
      hp.eventually (eventually_ge_atTop 0), hu] with n hy hn h
    exact div_le_div_of_nonneg_right (h.trans (div_le_self hn hA))
      (Real.log_nonneg (Real.one_le_rpow hy (div_nonneg (Nat.cast_nonneg _) hl.le)))

end QuantitativeInput
end Q484.Quant
