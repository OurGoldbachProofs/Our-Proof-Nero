import Q484.Quant.PowerLevel

namespace Q484.Quant

theorem level_antitone {C Y : ℝ} (hC : 0 < C) (hY : 0 ≤ Y) :
    Antitone (naturalLevel C Y) := by
  intro i j hij
  apply Nat.ceil_mono
  exact Real.rpow_le_rpow_of_exponent_le
    (Real.one_le_rpow (by norm_num) (mul_nonneg hC.le hY))
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hij))

theorem stage_envelope {C Y : ℝ} {b u : ℕ} (hb : 1 ≤ b) (hC : 0 < C)
    (hs : ScaleBound b u C) (hY : 4 ≤ Y) :
    4*Y ≤ (naturalLevel C Y u : ℝ) := by
  have hy : 0 ≤ Y := by linarith
  have he := Real.add_one_le_exp Y
  have h := hs.2 u le_rfl Y Y (Real.exp Y) hy le_rfl (Real.exp_pos _) (by
    rw [Real.log_exp]; linarith)
  have h1 : 1 ≤ powerLevel C Y u := Real.one_le_rpow
    (Real.one_le_rpow (by norm_num) (mul_nonneg hC.le hy)) (by positivity)
  calc
    4*Y ≤ (Real.exp Y)^2 := by nlinarith
    _ ≤ (Real.exp Y)^(2*b) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ powerLevel C Y u ^ ((1:ℝ)/20) := h
    _ ≤ powerLevel C Y u := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1:ℝ)/20 ≤ 1)
    _ ≤ _ := Nat.le_ceil _

theorem form_envelope {y Y C : ℝ} {b u : ℕ} (hb : 1 ≤ b) (hC : 0 < C)
    (hs : ScaleBound b u C) (hY : 4 ≤ Y) (hy : y ≤ Y) :
    (⌊(2:ℝ)^(4*y)⌋₊ : ℤ) ≤ ((2^(naturalLevel C Y u) : ℕ):ℤ) := by
  have h : (2:ℝ)^(4*y) ≤ (2:ℝ)^(naturalLevel C Y u) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((mul_le_mul_of_nonneg_left hy (by norm_num)).trans (stage_envelope hb hC hs hY))
  have hh := (Nat.floor_le (by positivity : 0 ≤ (2:ℝ)^(4*y))).trans h
  exact_mod_cast hh

end Q484.Quant

