import Q484.Spectral.Packing

namespace Q484.Tensor
open Q484.Spectral Real
set_option maxRecDepth 4096

private theorem packingRelative (A s U : ℕ) (hu : 2 ≤ U) (hs : s+1 ≤ U) :
    let r := max 1 (Nat.sqrt A / U^300)
    (r : ℝ) * packingBound A r s ≤ A * (1 + 1 / (U : ℝ)^200) := by
  intro r
  have h0 : 0 < U := by omega
  have hr : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have ha : A ≤ r * packingBound A r s :=
    (Nat.le_add_right _ _).trans (packing_capacity A r s hr).1
  have hx : (r * packingBound A r s - A) * U^200 ≤ A := by
    apply le_of_mul_le_mul_right _ h0
    calc
      _ = (r * packingBound A r s - A) * U^201 := by rw [pow_succ U 200, mul_assoc]
      _ ≤ (r * packingBound A r s - A) * (U^300)^2 := by
        rw [← pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h0 (by decide))
      _ ≤ (s+1) * A := packing_excess A (U^300) s
      _ ≤ A * U := by rw [mul_comm A U]; exact Nat.mul_le_mul_right _ hs
  have he : ((r : ℝ) * packingBound A r s - A) * (U : ℝ)^200 ≤ A := by
    have h := Nat.cast_le (α := ℝ) |>.mpr hx
    rw [Nat.cast_mul, Nat.cast_sub ha, Nat.cast_mul, Nat.cast_pow] at h
    exact h
  rw [mul_add, mul_one, ← mul_div_assoc, mul_one, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  exact he

private theorem packingLog (U : ℕ) (hu : 2 ≤ U) :
    2 * logb 2 (1 + 1 / (U : ℝ)^200) ≤ 1 / (U : ℝ)^100 := by
  have hu' : (2 : ℝ) ≤ U := by exact_mod_cast hu
  have h0 : 0 < (U : ℝ) := by linarith
  have h4 : (4 : ℝ) ≤ (U : ℝ)^100 := by
    calc
      _ = (2 : ℝ)^2 := by norm_num
      _ ≤ (U : ℝ)^2 := by gcongr
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hl : (1 : ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith
  have he := log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (U : ℝ)^200)
  rw [logb, ← mul_div_assoc, div_le_iff₀ (by linarith : 0 < log 2)]
  calc
    _ ≤ 2 * (1 / (U : ℝ)^200) := by linarith
    _ ≤ 1 / (U : ℝ)^100 * (1 / 2) := by
      rw [show 200 = 100 * 2 by decide, pow_mul]
      generalize (U : ℝ)^100 = x at h4 ⊢
      have hx : 0 < x := by linarith
      field_simp
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

set_option maxHeartbeats 1000000 in
theorem packedVolume (A I H s d U : ℕ) (hA : 0 < A) (hi : 0 < I) (hh : 0 < H)
    (hd : 0 < d) (hu : 2 ≤ U) (hs : s+1 ≤ U)
    (vol : (A : ℝ)*I*H ≤ 2^s*d*(1+1/(U : ℝ)^200)) :
    let r := max 1 (Nat.sqrt A / U^300)
    logb 2 ((r : ℝ)*I) + logb 2 ((packingBound A r s : ℝ)*H) ≤
      s + logb 2 d + 1/(U : ℝ)^100 := by
  intro r
  have hr : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hp : 0 < packingBound A r s := by
    have h := (packing_capacity A r s hr).1
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at h
    omega
  have h0 : 0 < U := by omega
  let f := 1 + 1 / (U : ℝ)^200
  have hf : 0 < f := by unfold f; positivity
  have bound : ((r : ℝ)*I) * ((packingBound A r s : ℝ)*H) ≤ (2 : ℝ)^s*d*f*f := by
    calc
      _ = (r : ℝ) * packingBound A r s * (I * (H : ℝ)) := by ring
      _ ≤ A * f * (I * (H : ℝ)) := mul_le_mul_of_nonneg_right
        (packingRelative A s U hu hs) (by positivity)
      _ = (A : ℝ)*I*H*f := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right vol hf.le
  have hl := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) bound
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) hf.ne',
    logb_mul (by positivity) hf.ne', logb_mul (show (2 : ℝ)^s ≠ 0 by positivity) (by positivity),
    logb_pow] at hl
  have h2 : logb 2 2 = 1 := div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [h2, mul_one] at hl
  have hlog : 2 * logb 2 f ≤ 1 / (U : ℝ)^100 := packingLog U hu
  linarith

end Q484.Tensor
