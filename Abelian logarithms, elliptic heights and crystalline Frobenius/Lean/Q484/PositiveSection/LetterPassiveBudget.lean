import Q484.Scales.LogScale

namespace Q484.PositiveSection
open Filter Q484.Scales Real

private theorem passiveExp {R : ℝ} (hr : 16 ≤ R) {k s u t : ℕ}
    (hk : ((k+3:ℕ):ℝ) ≤ R) (hs : s ≤ ⌈R⌉₊^(k+3))
    (hu : u ≤ ⌈R⌉₊^(k+3)) (ht : t ≤ ⌈R⌉₊^2) :
    1+(u:ℝ)*(s*(exp (R^2))^t) ≤ exp (R^5) := by
  have hr0 : 0 ≤ R := by linarith
  have hr1 : 1 ≤ R := by linarith
  have hc : (⌈R⌉₊:ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one hr0]
  have haux (n : ℕ) (hn : n ≤ ⌈R⌉₊^(k+3)) : (n:ℝ) ≤ exp (2*R^2) := by
    calc
      _ ≤ (⌈R⌉₊:ℝ)^(k+3) := by exact_mod_cast hn
      _ ≤ (exp (2*R))^(k+3) := pow_le_pow_left₀ (by positivity)
        (hc.trans (by linarith [Real.add_one_le_exp (2*R)])) _
      _ = exp (((k+3:ℕ):ℝ)*(2*R)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have ht' : (t:ℝ) ≤ (⌈R⌉₊:ℝ)^2 := by exact_mod_cast ht
  have ht'' : (t:ℝ) ≤ (2*R)^2 := ht'.trans (pow_le_pow_left₀ (by positivity) hc _)
  have hp : (u:ℝ)*(s*(exp (R^2))^t) ≤ exp (8*R^4) := by
    calc
      _ ≤ exp (2*R^2)*(exp (2*R^2)*(exp (R^2))^t) :=
        mul_le_mul (haux u hu) (mul_le_mul_of_nonneg_right (haux s hs) (by positivity))
          (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right ht'' (sq_nonneg R),
          pow_le_pow_right₀ hr1 (show 2 ≤ 4 by decide)]
  have h1 : 1 ≤ exp (8*R^4) := Real.one_le_exp_iff.mpr (by positivity)
  calc
    _ ≤ exp 1 * exp (8*R^4) := by
      nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) (exp_pos (8*R^4)).le]
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ R^4),
        one_le_pow₀ hr1 (n := 4)]

private theorem passiveOrder {R : ℝ} {k m f : ℕ} (hr : 16 ≤ R) (hm : 1 ≤ m)
    (hk : (2:ℝ)^(k+3) ≤ R) (hf : f ≤ ⌈R⌉₊^(k+3)) :
    ((⌈(m:ℝ)*R^40⌉₊ + f*(m-1) : ℕ):ℝ) ≤ (m:ℝ)*R^(k+41) := by
  have hr0 : 0 ≤ R := by linarith
  have hr1 : 1 ≤ R := by linarith
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hc : (⌈R⌉₊:ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one hr0]
  have hf' : (f:ℝ) ≤ R^(k+40) := by
    calc
      _ ≤ (⌈R⌉₊:ℝ)^(k+3) := by exact_mod_cast hf
      _ ≤ (2*R)^(k+3) := pow_le_pow_left₀ (by positivity) hc _
      _ ≤ R*R^(k+3) := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hk (by positivity)
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hr1 (by omega)
  have hh : (m:ℝ)*R^40 ≤ (m:ℝ)*R^(k+40) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega)) (by positivity)
  have h1 : 1 ≤ (m:ℝ)*R^(k+40) :=
    hm'.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr1))
  have hc' := Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)*R^40)
  have hm1 : ((m-1:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.sub_le m 1
  rw [Nat.cast_add, Nat.cast_mul, show k+41 = k+40+1 by omega, pow_succ R (k+40)]
  nlinarith [mul_le_mul hf' hm1 (by positivity) (by positivity),
    mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (m:ℝ)*R^(k+40))]

theorem letterPassiveBudget (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, let R := smoothR m
    ∀ s u f t : ℕ, s ≤ ⌈R⌉₊^(k+3) → u ≤ ⌈R⌉₊^(k+3) → f ≤ ⌈R⌉₊^(k+3) →
      t ≤ ⌈R⌉₊^2 → let T := jetOrder m + f*(m-1)
      (T:ℝ)*(1+(u:ℝ)*(s*(Real.exp (R^2))^t))^T ≤ (2:ℝ)^((m:ℝ)*R^(k+55)) := by
  filter_upwards [eventually_ge_atTop 1, smooth_top.eventually (eventually_ge_atTop 16),
    smooth_top.eventually (eventually_ge_atTop ((k+3:ℕ):ℝ)),
    smooth_top.eventually (eventually_ge_atTop ((2:ℝ)^(k+3)))] with m hm hr hk hk'
  let R := smoothR m
  change 16 ≤ R at hr
  have hr0 : 0 ≤ R := by linarith
  have hr1 : 1 ≤ R := by linarith
  dsimp only
  intro s u f t hs hu hf ht
  let T := jetOrder m + f*(m-1)
  have hT : (T:ℝ) ≤ (m:ℝ)*R^(k+41) := passiveOrder hr hm hk' hf
  have hp := passiveExp hr hk hs hu ht
  have hl : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hstep : 1+R^5 ≤ R^14*Real.log 2 := by
    have ha : 16*R^5 ≤ R^14 := by
      refine (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ R^5)).trans ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ hr1 (by decide)
    nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ R^14),
      one_le_pow₀ hr1 (n := 5)]
  calc
    _ ≤ exp (T:ℝ)*(exp (R^5))^T :=
      mul_le_mul (by linarith [Real.add_one_le_exp (T:ℝ)])
        (pow_le_pow_left₀ (by positivity) hp _) (by positivity) (by positivity)
    _ = exp ((T:ℝ)*(1+R^5)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    _ ≤ exp ((m:ℝ)*R^(k+41)*(R^14*Real.log 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul hT hstep (by positivity) (by positivity))
    _ = (2:ℝ)^((m:ℝ)*R^(k+55)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
        show k+55 = k+41+14 by omega, pow_add R (k+41) 14]
      ring_nf

end Q484.PositiveSection
