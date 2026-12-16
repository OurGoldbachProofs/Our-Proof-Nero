import Q484.PositiveSection.LetterAbsorb

namespace Q484.PositiveSection
open Filter Q484.Scales

private theorem mask_base_log {P s u : ℝ} (r : ℕ) (hp : 1 ≤ P)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hs' : s ≤ P) (hu' : u ≤ P) :
    Real.log (1 + s*u*(1+P)^r) ≤ ((r:ℝ)+3) * Real.log (2*P) := by
  have h₀ : 0 < P := by linarith
  have h₂ : 1 ≤ 2*P := by linarith
  have h : 1 + s*u*(1+P)^r ≤ (2*P)^(r+3) := by
    have h₁ : s*u*(1+P)^r ≤ (2*P)^(r+2) := by
      rw [pow_add (2*P) r 2, mul_comm ((2*P)^r), sq]
      exact mul_le_mul (mul_le_mul (by linarith) (by linarith) hu (by positivity))
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
    rw [pow_succ (2*P) (r+2)]
    have hx : 1 ≤ (2*P)^(r+2) := one_le_pow₀ h₂
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ (2*P)^(r+2) by positivity)]
  have he := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at he
  exact he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem letterMaskBudget (k a : ℕ) (ha : k+180 ≤ a) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let J₀ := m * ⌈R⌉₊^(k+65)
    ∀ s u f r : ℕ, s ≤ ⌈R⌉₊^(k+3) → u ≤ ⌈R⌉₊^(k+3) →
      f ≤ ⌈R⌉₊^(k+3) → r ≤ ⌈R⌉₊^2 →
      (1+(s:ℝ)*u*(1+J₀:ℝ)^r)^(jetOrder m+f*(m-1)) ≤ (2:ℝ)^((m:ℝ)*R^a) := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [letterLogSmooth, eventually_ge_atTop 1,
    smooth_top.eventually (eventually_ge_atTop 1),
    smooth_top.eventually (eventually_ge_atTop ((2:ℝ)^(k+65))),
    smooth_top.eventually (eventually_ge_atTop (21*((k:ℝ)+68)/Real.log 2))]
    with m hl hm hr hp hc
  intro R J₀ s u f r hs hu hf hq
  change 1 ≤ R at hr
  change Real.log (m : ℝ) ≤ R at hl
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0:ℝ) < m := zero_lt_one.trans_le hm'
  have hr₀ : 0 < R := zero_lt_one.trans_le hr
  have he : (⌈R⌉₊ : ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one hr₀.le]
  have hceil : 1 ≤ ⌈R⌉₊ := Nat.one_le_ceil_iff.mpr hr₀
  have hpow : (⌈R⌉₊ : ℝ)^(k+65) ≤ R^(k+66) := by
    refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
    rw [mul_pow, pow_succ' R (k+65)]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  have hJ : (J₀ : ℝ) ≤ (m:ℝ)*R^(k+66) := by
    unfold J₀
    rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left hpow hm₀.le
  have hJ₁ : (1:ℝ) ≤ J₀ := by
    exact_mod_cast (show 1 ≤ J₀ from Nat.mul_pos hm (pow_pos hceil _))
  have hsub : ⌈R⌉₊^(k+3) ≤ J₀ :=
    (Nat.pow_le_pow_right hceil (show k+3 ≤ k+65 by omega)).trans
      (Nat.le_mul_of_pos_left _ hm)
  have hlog : Real.log (2*(J₀:ℝ)) ≤ ((k:ℝ)+68)*R := by
    have hj := Real.log_le_log (show 0 < 2*(J₀:ℝ) by linarith)
      (mul_le_mul_of_nonneg_left hJ (by norm_num : (0:ℝ) ≤ 2))
    rw [Real.log_mul (by norm_num) (show (m:ℝ)*R^(k+66) ≠ 0 by positivity),
      Real.log_mul hm₀.ne' (by positivity),
      Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at hj
    linarith only [hj,hl,hr,Nat.cast_nonneg (α := ℝ) k,Real.log_le_sub_one_of_pos hr₀,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr₀) (Nat.cast_nonneg (α := ℝ) k)]
  have hq' : (r:ℝ)+3 ≤ 7*R^2 := by
    have hq₀ : (r:ℝ) ≤ (⌈R⌉₊:ℝ)^2 := by exact_mod_cast hq
    linarith only [hq₀.trans (pow_le_pow_left₀ (by positivity) he 2),
      (show 1 ≤ R^2 from one_le_pow₀ hr)]
  have hbase : Real.log (1+(s:ℝ)*u*(1+J₀:ℝ)^r) ≤ 7*R^2*(((k:ℝ)+68)*R) := by
    refine (mask_base_log r hJ₁ (Nat.cast_nonneg s) (Nat.cast_nonneg u)
      (Nat.cast_le.mpr (hs.trans hsub)) (Nat.cast_le.mpr (hu.trans hsub))).trans ?_
    exact mul_le_mul hq' hlog (Real.log_nonneg (by linarith)) (by positivity)
  have hT : ((jetOrder m+f*(m-1) : ℕ):ℝ) ≤ 3*((m:ℝ)*R^(k+66)) := by
    have h₁ : (1:ℝ) ≤ m*R^(k+66) := hJ₁.trans hJ
    have h₂ : (m:ℝ)*R^40 ≤ m*R^(k+66) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) hm₀.le
    have h₃ : (jetOrder m : ℝ) < (m:ℝ)*R^40+1 :=
      Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)*R^40 by positivity)
    have h₄ : f*(m-1) ≤ J₀ := by
      rw [mul_comm]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (hf.trans (Nat.pow_le_pow_right hceil (by omega)))
    rw [Nat.cast_add]
    linarith only [h₁,h₂,h₃,hJ,(Nat.cast_le.mpr h₄ : ((f*(m-1):ℕ):ℝ) ≤ J₀)]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_pow]
  refine (mul_le_mul hT hbase (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    (by positivity)).trans ?_
  calc
    _ = (m:ℝ)*R^(k+69)*(21*((k:ℝ)+68)) := by
      rw [show k+69 = (k+66)+3 by omega, pow_add R (k+66) 3]
      ring
    _ ≤ (m:ℝ)*R^(k+69)*(R*Real.log 2) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp hc) (by positivity)
    _ = Real.log 2 * ((m:ℝ)*R^(k+70)) := by rw [pow_succ R (k+69)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) hm₀.le) ht.le

end Q484.PositiveSection

