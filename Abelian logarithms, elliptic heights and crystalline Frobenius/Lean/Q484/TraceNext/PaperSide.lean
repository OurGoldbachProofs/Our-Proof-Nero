import Q484.TraceNext.LocalThreshold

namespace Q484.TraceNext

theorem paperSideCost {R : ℝ} (hR : 2 ≤ R) :
    2*(⌈2*R⌉₊:ℝ)^3 ≤ R^30 := by
  have h1 : 1 ≤ R := by linarith
  have hr : 0 < R := by linarith
  calc
    _ ≤ 2*(3*R)^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (localCeil_le_three R h1) _) (by norm_num)
    _ = 54*R^3 := by ring
    _ ≤ R^6*R^3 := mul_le_mul_of_nonneg_right
      (le_trans (by norm_num : (54:ℝ) ≤ 2^6) (pow_le_pow_left₀ (by norm_num) hR _))
      (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ h1 (by decide)

theorem paperSideInv {R : ℝ} (hR : 2 ≤ R) :
    (R^30)⁻¹ ≤ (2*(⌈2*R⌉₊:ℝ)^3)⁻¹ := by
  have hc : 0 < ⌈2*R⌉₊ := Nat.ceil_pos.mpr (by linarith)
  exact inv_anti₀ (by positivity) (paperSideCost hR)

theorem paperSideRank {R : ℝ} (hR : 2 ≤ R) {r n : ℕ}
    (h : (r:ℝ) ≤ (R^30)⁻¹*n) : 2*⌈2*R⌉₊^3*r ≤ n := by
  have hr : 0 < R := by linarith
  have h' := (le_inv_mul_iff₀ (by positivity : 0 < R^30)).mp h
  exact_mod_cast (mul_le_mul_of_nonneg_right (paperSideCost hR) (Nat.cast_nonneg r)).trans h'

open Filter in
theorem paperRankCost {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) (K : ℝ) :
    ∀ᶠ i in atTop, let R := x i
      ∀ {r n : ℕ}, (r:ℝ) ≤ K*(R^30)⁻¹*n → 2*⌈2*R⌉₊^3*r ≤ n := by
  filter_upwards [hx.eventually (eventually_ge_atTop (max 54 K))] with i hi
  intro R r n h
  have h54 : 54 ≤ R := (le_max_left _ _).trans hi
  have hK : K ≤ R := (le_max_right _ _).trans hi
  have h1 : 1 ≤ R := by linarith
  have hr : 0 < R := by linarith
  have hcost : 2*(⌈2*R⌉₊:ℝ)^3 * K ≤ R^30 := by
    calc
      _ ≤ 2*(⌈2*R⌉₊:ℝ)^3 * R := mul_le_mul_of_nonneg_left hK (by positivity)
      _ ≤ 2*(3*R)^3 * R := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (localCeil_le_three R h1) _) (by norm_num)) hr.le
      _ = 54*R^4 := by ring
      _ ≤ R*R^4 := mul_le_mul_of_nonneg_right h54 (by positivity)
      _ = R^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have hcoef : 2*(⌈2*R⌉₊:ℝ)^3 * K * (R^30)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < R^30), one_mul]
    exact hcost
  have hfinal : 2*(⌈2*R⌉₊:ℝ)^3 * r ≤ (n:ℝ) := by
    calc
      _ ≤ 2*(⌈2*R⌉₊:ℝ)^3 * (K*(R^30)⁻¹*n) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2*(⌈2*R⌉₊:ℝ)^3 * K * (R^30)⁻¹ * n := by ring
      _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg n) hcoef
  exact_mod_cast hfinal

theorem paperSide (m : ℕ) {R D a C : ℝ} (hR : 2 ≤ R) (hD : 2 ≤ D)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hscale : (2:ℝ)^(2*a) ≤ 2*R) :
    (m:ℝ)*D^(2*a)*R^C ≤ (m:ℝ)*(⌊D⌋₊:ℝ)^(2*a)*(2*R)^(C+1) := by
  have hr : 0 < R := by linarith
  have hd : 0 < D := by linarith
  have hf : D ≤ 2*(⌊D⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one D]
  calc
    _ ≤ (m:ℝ)*(2*(⌊D⌋₊:ℝ))^(2*a)*(2*R)^C := mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hf (by positivity)) (by positivity))
      (Real.rpow_le_rpow hr.le (by linarith) hC) (by positivity) (by positivity)
    _ = (m:ℝ)*(⌊D⌋₊:ℝ)^(2*a)*(2*R)^C * 2^(2*a) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _)]
      ring
    _ ≤ (m:ℝ)*(⌊D⌋₊:ℝ)^(2*a)*(2*R)^C * (2*R) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by rw [Real.rpow_add (by positivity : 0 < 2*R), Real.rpow_one, mul_assoc]

end Q484.TraceNext
