import Q484.Compression.CosetPowerScale

namespace Q484.PositiveSection
open Q484.Scales Q484.Compression Filter

theorem movingPaperSize {m D : ℕ → ℕ} (scale : PaperScale m D)
    (a p : ℝ) (ha : 0 ≤ a) (hp : 1 ≤ p) (k : ℕ) :
    ∀ᶠ i in atTop,
      let S := precision a (m i) (D i)
      let R := smoothR (m i)^p
      let J₀ := m i * ⌈smoothR (m i)⌉₊^(k+65)
      1 ≤ S ∧ 16 ≤ R ∧ Real.log S ≤ R ∧ 1 + (J₀:ℝ) ≤ Real.exp R := by
  filter_upwards [scale.precision_square a 0,
    scale.precision_square 0 ((2*(k+65):ℕ):ℝ),
    scale.m_top.eventually (eventually_ge_atTop 2),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 16),
    coset_power_scale scale 3 0 0 p hp] with i hs hj hm hd hr hpow
  intro S R J₀
  have hm' : (2:ℝ) ≤ m i := by exact_mod_cast hm
  have hd' : (1:ℝ) ≤ D i := by exact_mod_cast hd
  have hr' : 16 ≤ smoothR (m i) := hr
  have hr0 : 0 ≤ smoothR (m i) := by linarith
  have hR : 16 ≤ R := hr'.trans (by
    simpa [R] using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ smoothR (m i) by linarith) hp)
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le (by linarith : (1:ℝ) ≤ m i)
    (Real.one_le_rpow hd' (by positivity : 0 ≤ 2*a))
  have hlarge : (m i:ℝ)^3 ≤ Real.exp R := by
    have h := (hpow (fun _ => 0) (fun _ => by simp)).2
    rw [Nat.cast_pow,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_of_le_one_left (show 0 ≤ R by linarith)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  have hgap : 1 + (m i:ℝ)^2 ≤ (m i:ℝ)^3 := by
    have hsq : 1 ≤ (m i:ℝ)^2 := one_le_pow₀ (by linarith)
    rw [pow_succ (m i:ℝ) 2]
    exact (add_le_add hsq le_rfl).trans
      ((mul_two ((m i:ℝ)^2)).symm.le.trans (mul_le_mul_of_nonneg_left hm' (sq_nonneg _)))
  have hceil : (⌈smoothR (m i)⌉₊:ℝ) ≤ smoothR (m i)^2 := by
    nlinarith [Nat.ceil_lt_add_one hr0]
  simp only [Real.rpow_zero, mul_one] at hs
  simp only [precision, mul_zero, Real.rpow_zero, mul_one, Real.rpow_natCast] at hj
  refine ⟨hS,hR,?_,?_⟩
  · exact (Real.log_le_iff_le_exp (zero_lt_one.trans_le hS)).mpr
      (hs.trans ((le_add_of_nonneg_left zero_le_one).trans (hgap.trans hlarge)))
  · refine le_trans ?_ (hgap.trans hlarge)
    apply add_le_add le_rfl
    unfold J₀
    rw [Nat.cast_mul,Nat.cast_pow]
    refine le_trans ?_ hj
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil _)
      (Nat.cast_nonneg _)

#print axioms movingPaperSize
end Q484.PositiveSection
