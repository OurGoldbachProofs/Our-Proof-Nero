import Q484.Scales.TensorScale

namespace Q484.Scales
open Filter Asymptotics

noncomputable def gridS (k m : ℕ) : ℕ :=
  ⌊Real.logb 2 ((m:ℝ)^k / smoothR m ^ 20)⌋₊

theorem dyadic_floor {x : ℝ} (hx : 1 ≤ x) :
    (2:ℝ)^⌊Real.logb 2 x⌋₊ ≤ x := by
  have hl : 0 ≤ Real.logb 2 x :=
    div_nonneg (Real.log_nonneg hx) (Real.log_nonneg (by norm_num))
  rw [← Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Nat.floor_le hl)).trans_eq (Real.rpow_logb (by norm_num) (by norm_num)
      (zero_lt_one.trans_le hx))

theorem PaperScale.grid_dyadic {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop,
      16 * gridZ (m i) * (2:ℝ)^gridS k (m i) ≤ (m i:ℝ)^k ∧
      (2:ℝ)^gridS k (m i) * smoothR (m i)^20 ≤ (m i:ℝ)^k := by
  have he := exp_little (F := fun i => smoothR (m i)) (G := fun i => (m i:ℝ))
    (Eventually.of_forall fun _ => smoothR_pos _)
    (tendsto_natCast_atTop_atTop.comp h.m_top) (h.log_R.trans h.log_D)
    ((20:ℕ):ℝ) (show 0 < (k:ℝ) by positivity)
  filter_upwards [he.def (show (0:ℝ) < 1 by norm_num),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 16)] with i hi hr
  have hp := smoothR_pos (m i)
  change 16 ≤ smoothR (m i) at hr
  have h1 : 1 ≤ smoothR (m i) := by linarith
  simp only [Real.rpow_natCast, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (pow_nonneg hp.le 20),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) (m i)) k)] at hi
  have hcap : (2:ℝ)^gridS k (m i) * smoothR (m i)^20 ≤ (m i:ℝ)^k := by
    apply (le_div_iff₀ (pow_pos hp 20)).mp
    exact dyadic_floor ((one_le_div (pow_pos hp 20)).mpr hi)
  have hz : gridZ (m i) ≤ smoothR (m i) := by
    unfold gridZ
    simpa using Real.rpow_le_rpow_of_exponent_le h1 (show (1/4:ℝ) ≤ 1 by norm_num)
  refine ⟨?_, hcap⟩
  rw [mul_comm]
  apply le_trans _ hcap
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ smoothR (m i) * smoothR (m i) :=
      mul_le_mul hr hz (Real.rpow_nonneg hp.le _) hp.le
    _ = smoothR (m i) ^ 2 := (sq _).symm
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)

end Q484.Scales
