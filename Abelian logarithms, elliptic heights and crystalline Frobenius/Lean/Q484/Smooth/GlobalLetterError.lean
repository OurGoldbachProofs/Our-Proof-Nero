import Q484.Scales.Absorption

namespace Q484.Smooth
open Q484.Scales Filter

theorem globalLetterError {m D : ℕ → ℕ} (h : PaperScale m D) {α : ℝ} (ha : 0 ≤ α)
    (v d k : ℕ) (hd : 0 < α ∨ k+49 ≤ d) :
    ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let M := ⌈precision α (m j) (D j) * R ^ ((d+1:ℕ):ℝ)⌉₊
      ∀ J ≤ m j * ⌈smoothR (m j)⌉₊^(k+45), (1/2 : ℝ)^(M/2) / (1 / R^v)^J ≤ (1/2 : ℝ)^(M/4) := by
  have hmass : ∀ᶠ j in atTop, 8 * 2^(k+45) * (v : ℝ) * smoothR (m j)^(k+46) ≤
      (D j : ℝ)^(2*α) * smoothR (m j)^((d+1:ℕ):ℝ) := by
    rcases hd with hα | hd
    · filter_upwards [(smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
        h.absorb 1 (8 * 2^(k+45) * v) 0 ((k+46 : ℕ) : ℝ) (show 0 < 2*α by positivity)] with j hr habs
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow hr (by positivity : (0 : ℝ) ≤ ((d+1:ℕ):ℝ))))
      simpa only [Real.rpow_zero,mul_one,Real.rpow_natCast] using habs
    · filter_upwards [(smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
        (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (8 * 2^(k+45) * (v : ℝ))),
        h.D_top.eventually (eventually_ge_atTop 1)] with j hr hv hD
      rw [Real.rpow_natCast]
      have hR := smoothR_pos (m j)
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity)
        (Real.one_le_rpow (by exact_mod_cast hD : (1 : ℝ) ≤ D j) (by positivity)))
      refine (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ smoothR (m j)^(k+46))).trans ?_
      rw [Function.comp_apply, ← pow_succ']
      exact pow_le_pow_right₀ hr (by omega)
  filter_upwards [(smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    hmass] with j hr haux
  intro R M J hJ
  have hR : 1 ≤ R := hr
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hceil : (⌈R⌉₊ : ℝ) ≤ 2 * R := by linarith [Nat.ceil_lt_add_one hR0.le]
  have hpow : R ≤ (2 : ℝ)^⌈R⌉₊ :=
    (Nat.le_ceil R).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := ⌈R⌉₊)).le)
  have hcost : 4 * (⌈R⌉₊ * v * J) ≤ M := by
    have hJ' : (J : ℝ) ≤ (m j : ℝ) * (2 * R)^(k+45) := by
      have hj : (J : ℝ) ≤ (m j : ℝ) * (⌈R⌉₊ : ℝ)^(k+45) := by exact_mod_cast hJ
      exact hj.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hceil _) (by positivity))
    have hbound : (4 : ℝ) * ((⌈R⌉₊ : ℝ) * v * J) ≤ (M : ℝ) := by
      calc
        _ ≤ 4 * ((2 * R) * v * ((m j : ℝ) * (2 * R)^(k+45))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul_of_nonneg_right hceil (by positivity)) hJ' (by positivity) (by positivity))
            (by positivity)
        _ = (m j : ℝ) * (8 * 2^(k+45) * v * R^(k+46)) := by
          rw [mul_pow, show k+46 = (k+45)+1 by omega, pow_succ R (k+45)]
          ring
        _ ≤ precision α (m j) (D j) * R ^ ((d+1:ℕ):ℝ) := by
          unfold precision
          rw [mul_assoc (m j : ℝ) ((D j : ℝ)^(2*α))]
          exact mul_le_mul_of_nonneg_left haux (Nat.cast_nonneg _)
        _ ≤ (M : ℝ) := Nat.le_ceil _
    exact_mod_cast hbound
  have hhalf : ⌈R⌉₊ * v * J + M/4 ≤ M/2 := by omega
  rw [one_div, one_div, inv_pow, inv_pow, inv_pow, div_inv_eq_mul, inv_mul_eq_div]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^(M/2))).mpr
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2^(M/4))]
  calc
    _ ≤ (((2 : ℝ)^⌈R⌉₊)^v)^J * 2^(M/4) := by gcongr
    _ = (2 : ℝ)^(⌈R⌉₊ * v * J + M/4) := by rw [pow_add, pow_mul, pow_mul]
    _ ≤ (2 : ℝ)^(M/2) := pow_le_pow_right₀ (by norm_num) hhalf

end Q484.Smooth



