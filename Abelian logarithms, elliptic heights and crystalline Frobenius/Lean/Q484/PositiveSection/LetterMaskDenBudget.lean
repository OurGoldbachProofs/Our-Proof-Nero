import Q484.PositiveSection.LetterAbsorb

namespace Q484.PositiveSection
open Filter Q484.Scales
set_option maxHeartbeats 1000000

theorem letterMaskDenBudget (k C a : ℕ) (ha : k + 180 ≤ a) :
    ∀ᶠ m : ℕ in atTop, ∀ f t g : ℕ,
      f ≤ ⌈smoothR m⌉₊^(k+3) → t ≤ ⌈smoothR m⌉₊^(k+3) → 0 < g → g ≤ m^C →
      let T := jetOrder m + f*(m-1)
      let q := g^t * T.factorial
      0 < q ∧ Real.log (q:ℝ) ≤ (m:ℝ)*smoothR m^(a:ℝ)*Real.log 2 := by
  filter_upwards [letterAbsorb (1 / Real.log 2) C (k+42),
    smooth_top.eventually (eventually_ge_atTop 3),
    smooth_top.eventually (eventually_ge_atTop ((2:ℝ)^(k+3))),
    eventually_ge_atTop 1] with m hab hr hk hm
  intro f t g hf ht hg hgm T q
  let R := smoothR m
  have hp : 0 < R := smoothR_pos m
  have hr1 : 1 ≤ R := by change 3 ≤ R at hr; linarith
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hbase : 1 ≤ (m:ℝ)*R^(k+41) := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hr1)
  have hc : (↑(⌈R⌉₊^(k+3) : ℕ) : ℝ) ≤ R^(k+41) := by
    rw [Nat.cast_pow]
    calc
      _ ≤ (2*R)^(k+3) := pow_le_pow_left₀ (by positivity)
        (by linarith [Nat.ceil_lt_add_one hp.le]) _
      _ = (2:ℝ)^(k+3) * R^(k+3) := mul_pow _ _ _
      _ ≤ R * R^(k+3) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = R^(k+3+1) := by rw [pow_succ R (k+3), mul_comm]
      _ ≤ _ := pow_le_pow_right₀ hr1 (by omega)
  have ht' : (t:ℝ) ≤ (m:ℝ)*R^(k+42) := by
    refine ((Nat.cast_le (α := ℝ)).mpr ht).trans (hc.trans ?_)
    exact (pow_le_pow_right₀ hr1 (by omega : k+41 ≤ k+42)).trans
      (le_mul_of_one_le_left (by positivity) hm1)
  have hT : (T:ℝ) ≤ (m:ℝ)*R^(k+42) := by
    have hjet : (jetOrder m:ℝ) ≤ (m:ℝ)*R^(k+41)+1 :=
      (Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)*R^40 by positivity)).le.trans
        (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega))
          (Nat.cast_nonneg _)) le_rfl)
    have hprod : (f:ℝ)*((m-1:ℕ):ℝ) ≤ (m:ℝ)*R^(k+41) := by
      rw [mul_comm]
      exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _))
        ((Nat.cast_le.mpr hf).trans hc) (by positivity) (by positivity)
    change 3 ≤ R at hr
    dsimp only [T]
    rw [Nat.cast_add, Nat.cast_mul, show k+42 = (k+41)+1 by omega, pow_succ, ← mul_assoc]
    linarith only [hjet, hprod, hbase,
      mul_le_mul_of_nonneg_left hr (show 0 ≤ (m:ℝ)*R^(k+41) by positivity)]
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hj : (0:ℝ) < T.factorial := by exact_mod_cast Nat.factorial_pos T
  have hfac : Real.log (T.factorial:ℝ) ≤ T * Real.log ((T:ℝ)+1) := by
    rw [← Real.log_pow]
    have hnat : T.factorial ≤ (T+1)^T :=
      (Nat.factorial_le_pow T).trans (Nat.pow_le_pow_left (Nat.le_succ T) T)
    exact Real.log_le_log hj (by exact_mod_cast hnat)
  have hg' := Real.log_le_log (show 0 < (g:ℝ) by positivity) (Nat.cast_le.mpr hgm)
  have hlg := Real.log_nonneg (show 1 ≤ ((m^C:ℕ):ℝ) by exact_mod_cast one_le_pow₀ hm)
  have hlt := Real.log_nonneg (show 1 ≤ (T:ℝ)+1 by simp)
  refine ⟨Nat.mul_pos (pow_pos hg _) (Nat.factorial_pos _), ?_⟩
  dsimp only [q]
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) hj.ne', Real.log_pow,
    Real.rpow_natCast]
  have h := hab t T ht' hT
  rw [one_div, mul_assoc, ← div_eq_inv_mul, div_le_iff₀ h2] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega)) (Nat.cast_nonneg _)) h2.le))
  refine (add_le_add (mul_le_mul_of_nonneg_left hg' (Nat.cast_nonneg _)) hfac).trans ?_
  have hs := smoothR_pos m
  linarith only [mul_nonneg (show 0 ≤ (t:ℝ)+T+1 by positivity) hs.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hlg, mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hlt,
    hlg, hlt, Nat.cast_nonneg (α := ℝ) T, Nat.cast_nonneg (α := ℝ) t]

end Q484.PositiveSection
