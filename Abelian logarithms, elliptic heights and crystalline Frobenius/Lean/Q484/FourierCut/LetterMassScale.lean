import Q484.Scales.Paper

namespace Q484.FourierCut
open Filter Q484.Scales

set_option maxHeartbeats 1400000

private theorem letter_log_bound (D z M : ℕ) (b F P : ℝ) (hp : 1 ≤ P) (hm : P ≤ M) :
    Real.log (((D : ℝ)+1)^z * (Real.exp (b*M) * Real.exp (F*P) + 2)) ≤
    (z : ℝ) * D + ((|b| + |F|) * M + 2) := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, ← Real.exp_add]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [Real.log_le_sub_one_of_pos (show 0 < (D : ℝ)+1 by positivity)]
  · let x := (|b| + |F|) * (M : ℝ)
    have hx : 0 ≤ x := by unfold x; positivity
    have hle : b * M + F * P ≤ x := by
      unfold x
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
        (mul_le_mul (le_abs_self _) hm (by linarith) (abs_nonneg _))
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    change Real.exp _ + 2 ≤ Real.exp (x + 2)
    rw [Real.exp_add x]
    nlinarith [Real.exp_le_exp.mpr hle, Real.add_one_le_exp x, Real.add_one_le_exp 2]

private theorem letter_numeric (A z m : ℕ) (b F P R : ℝ) (hp : 1 ≤ P) (hr : 1 ≤ R)
    (hc : ((z : ℝ) * (3 * A) + (|b| + |F|) * 2 + 2 + 2 * (3 * A) * Real.log 2) ≤
      R * Real.log 2) :
    let M := ⌈P * R ^ m⌉₊
    let D := A * (M + 1)
    (((D : ℝ) + 1)^z * (Real.exp (b * M) * Real.exp (F * P) + 2)) *
      ((2 : ℝ)^⌈R^2⌉₊)^D ≤ (2 : ℝ)^⌈P * R^(m+5)⌉₊ := by
  intro M D
  let T := P * R^m
  have hT : P ≤ T := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hr)
  have ht := hp.trans hT
  have hm : T ≤ (M : ℝ) := Nat.le_ceil _
  have hm' : (M : ℝ) ≤ 2 * T := by
    have he : (M : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ T)
    linarith
  have hd : (D : ℝ) ≤ 3 * A * T := by
    unfold D
    push_cast
    rw [mul_comm (3 : ℝ) (A : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 1 ≤ R^2 := one_le_pow₀ hr
  have hn : (⌈R^2⌉₊ : ℝ) ≤ 2 * R^2 := by
    linarith [Nat.ceil_lt_add_one (sq_nonneg R)]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  refine (add_le_add (letter_log_bound D z M b F P hp (hT.trans hm))
    (mul_le_mul hd (mul_le_mul_of_nonneg_right hn hlog.le) (by positivity)
      (mul_nonneg (by positivity) (zero_le_one.trans ht)))).trans ?_
  let C := (z : ℝ) * (3 * A) + (|b| + |F|) * 2 + 2
  have hC : 0 ≤ C := by unfold C; positivity
  have hT0 : 0 < T := by linarith
  have hR0 : 0 < R := by linarith
  have ht' : (z : ℝ) * D + ((|b| + |F|) * M + 2) ≤ C * T := by
    unfold C
    linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg z),
      mul_le_mul_of_nonneg_left hm' (show 0 ≤ |b| + |F| by positivity)]
  calc
    _ ≤ C * T * R^2 + 3 * A * T * (2 * R^2 * Real.log 2) :=
      add_le_add (ht'.trans (le_mul_of_one_le_right (by positivity) h2)) le_rfl
    _ = (C + 2 * (3 * A) * Real.log 2) * (T * R^2) := by ring
    _ ≤ (R * Real.log 2) * (T * R^2) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = T * R^3 * Real.log 2 := by ring
    _ ≤ T * R^5 * Real.log 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by norm_num : 3 ≤ 5)) hT0.le) hlog.le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hlog.le
      rw [show T * R^5 = P * R^(m+5) by unfold T; rw [pow_add, mul_assoc]]
      exact Nat.le_ceil _

theorem letter_mass_scale {scale aux : ℕ → ℕ} (h : PaperScale scale aux)
    {α : ℝ} (hα : 0 ≤ α) (n D₀ d d₀ z : ℕ) (Q₀ F₀ : ℝ) :
    ∀ᶠ j in atTop,
    let R := smoothR (scale j)
    let L₀ := F₀ * precision α (scale j) (aux j)
    let M := ⌈precision α (scale j) (aux j) * R ^ ((d₀+1:ℕ):ℝ)⌉₊
    let D := ((n+1) * (D₀ + d + 2) + 2) * (M + 1)
    let B := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)
    (((D : ℝ)+1)^z * (B * Real.exp L₀ + 2)) * ((2 : ℝ)^⌈R^2⌉₊)^D ≤
      (2 : ℝ)^⌈precision α (scale j) (aux j) * R ^ ((d₀+6:ℕ):ℝ)⌉₊ := by
  let A := ((n+1) * (D₀ + d + 2) + 2)
  let b := (↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2
  have ht : Tendsto (fun j => smoothR (scale j)) atTop atTop := smooth_top.comp h.m_top
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (((z : ℝ) * (3 * A) + (|b| + |F₀|) * 2 + 2 +
      2 * (3 * A) * Real.log 2) / Real.log 2)),
    h.m_top.eventually (eventually_ge_atTop 1), h.D_top.eventually (eventually_ge_atTop 1)]
    with j hr hc hm ha
  have hp : 1 ≤ precision α (scale j) (aux j) := by
    unfold precision
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
      (Real.one_le_rpow (by exact_mod_cast ha) (by positivity))
  simp only [Real.rpow_natCast]
  exact letter_numeric A z (d₀+1) b F₀ _ _ hp hr ((div_le_iff₀ hl).mp hc)

end Q484.FourierCut
