import Mathlib

namespace Q484.Tensor
open Filter Asymptotics

-- Receiving-place loss after traversing the chain and raising to the t-th power.
theorem local_loss (P b : ℝ) (n t : ℕ)
    (h : b * ((n : ℝ) + (n + 1 : ℝ) * t) ≤ 29 * P) :
    (2 : ℝ) ^ (-(30 * P)) * ((2 : ℝ) ^ b) ^ n *
      (((2 : ℝ) ^ b) ^ (n + 1)) ^ t ≤ (2 : ℝ) ^ (-P) := by
  rw [← pow_mul]
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hpow (k : ℕ) : ((2 : ℝ) ^ b) ^ k = (2 : ℝ) ^ (b * k) := by
    rw [Real.rpow_mul h2.le, Real.rpow_natCast]
  rw [hpow, hpow, ← Real.rpow_add h2, ← Real.rpow_add h2]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

theorem local_loss_scale {ι : Type*} {l : Filter ι}
    (m D R : ι → ℝ) (n U : ι → ℕ) (C a : ℝ) (ha : 0 < a)
    (hp : ∀ᶠ i in l, 0 ≤ m i ∧ 1 ≤ D i ∧ 1 ≤ R i ∧
      1 ≤ U i ∧ n i ≤ U i ^ 2)
    (hu : (fun i => (U i : ℝ) ^ 102) =o[l] R)
    (hr : (fun i => Real.log (R i)) =o[l] (fun i => Real.log (D i))) :
    ∀ᶠ i in l, m i * R i ^ C *
      ((n i : ℝ) + (n i + 1 : ℝ) * ((U i ^ 100 : ℕ) : ℝ)) ≤
      29 * (m i * D i ^ (2 * a)) := by
  filter_upwards [hp, hu.bound zero_lt_one,
    (hr.const_mul_left (C + 1)).bound (show 0 < 2 * a by positivity)] with i hi hU hR
  obtain ⟨hm, hd, hr', hu', hn⟩ := hi
  have hD := zero_lt_one.trans_le hd
  have hR' := zero_lt_one.trans_le hr'
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hd)] at hR
  have hpow : R i ^ (C + 1) ≤ D i ^ (2 * a) := by
    rw [Real.rpow_def_of_pos hR', Real.rpow_def_of_pos hD]
    apply Real.exp_le_exp.mpr
    linarith [(le_abs_self _).trans hR]
  have h102 : (U i : ℝ) ^ 102 ≤ R i := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (U i : ℝ)^102),
      abs_of_pos hR', one_mul] using hU
  have h1 : (1 : ℝ) ≤ U i := by exact_mod_cast hu'
  have h2 : (n i : ℝ) ≤ (U i : ℝ) ^ 2 := by exact_mod_cast hn
  have hn1 := h2.trans (pow_le_pow_right₀ h1 (by decide : 2 ≤ 102))
  have ht : ((U i ^ 100 : ℕ) : ℝ) ≤ (U i : ℝ) ^ 102 := by
    push_cast
    exact pow_le_pow_right₀ h1 (by decide)
  have hnt := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ ((U i ^ 100 : ℕ) : ℝ) by positivity)
  rw [Nat.cast_pow, ← pow_add] at hnt
  have hc : (n i : ℝ) + (n i + 1 : ℝ) * ((U i ^ 100 : ℕ) : ℝ) ≤ 29 * R i := by
    push_cast at ht ⊢
    change (n i : ℝ) * (U i : ℝ)^100 ≤ (U i : ℝ)^102 at hnt
    linarith
  rw [Real.rpow_add hR', Real.rpow_one] at hpow
  have hmul := mul_le_mul_of_nonneg_left hc (show 0 ≤ m i * R i ^ C by positivity)
  linarith [mul_le_mul_of_nonneg_left hpow hm]

theorem local_loss_eventually {ι : Type*} {l : Filter ι}
    (m D R : ι → ℝ) (n U : ι → ℕ) (C a : ℝ) (ha : 0 < a)
    (hp : ∀ᶠ i in l, 0 ≤ m i ∧ 1 ≤ D i ∧ 1 ≤ R i ∧
      1 ≤ U i ∧ n i ≤ U i ^ 2)
    (hu : (fun i => (U i : ℝ) ^ 102) =o[l] R)
    (hr : (fun i => Real.log (R i)) =o[l] (fun i => Real.log (D i))) :
    ∀ᶠ i in l,
      let P := m i * D i ^ (2 * a)
      let B := (2 : ℝ) ^ (m i * R i ^ C)
      (2 : ℝ) ^ (-(30 * P)) * B ^ n i *
        (B ^ (n i + 1)) ^ (U i ^ 100) ≤ (2 : ℝ) ^ (-P) := by
  filter_upwards [local_loss_scale m D R n U C a ha hp hu hr] with i hi
  exact local_loss _ _ (n i) (U i ^ 100) hi

end Q484.Tensor
