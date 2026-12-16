import Q484.Spectral.Packing

namespace Q484.Tensor
open Q484.Spectral Filter

/-- Appendix, lines 4865–4877. The factor 64 leaves an integral six-bit
allowance for the rounded square root and the packing constant. -/
theorem packedSquare (A T s : ℕ) (ha : 0 < A) (ht : 0 < T) (hs : s ≤ T) :
    (packingBound A (max 1 (Nat.sqrt A / T)) s)^2 ≤ 2^6 * T^2 * A := by
  have hroot : 1 ≤ Nat.sqrt A := by
    by_contra! h
    have hy := Nat.lt_succ_sqrt A
    rw [show Nat.sqrt A = 0 by omega] at hy
    simp at hy
    omega
  calc
    _ ≤ (3 * T * (Nat.sqrt A + 1))^2 :=
      Nat.pow_le_pow_left (packing_bound_sqrt A T s ht hs) _
    _ ≤ (3 * T * (2 * Nat.sqrt A))^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = 36 * T^2 * (Nat.sqrt A * Nat.sqrt A) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.sqrt_le A)

theorem packedGap (A H U s : ℕ) (ha : 0 < A) (hh : 0 < H) (hu : 0 < U) (hs : s ≤ U)
    (hgain : 7 * Real.log 2 + 600 * Real.log U ≤
      (s:ℝ) * Real.log 2 - Real.log A - 2 * Real.log H) :
    1 ≤ (s:ℝ) - 2 * Real.logb 2
      ((packingBound A (max 1 (Nat.sqrt A / U^300)) s : ℝ) * (H:ℝ)) := by
  let r := max 1 (Nat.sqrt A / U^300)
  have hr : 0 < r := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hb : 0 < packingBound A r s := by
    have hx := (packing_capacity A r s hr).1
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hx
    omega
  have hs' : s ≤ U^300 := hs.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hu (show 1 ≤ (300:ℕ) by decide))
  have hsq : (packingBound A r s : ℝ)^2 ≤ (2:ℝ)^6 * ((U:ℝ)^300)^2 * (A:ℝ) := by
    exact_mod_cast packedSquare A (U^300) s (by assumption) (by positivity) hs'
  have hrb : 0 < (packingBound A r s : ℝ) := by exact_mod_cast hb
  have hx := Real.log_le_log (pow_pos hrb 2) hsq
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hx
  norm_num only [Nat.cast_ofNat] at hx
  change 1 ≤ (s:ℝ) - 2 * Real.logb 2 ((packingBound A r s : ℝ) * (H:ℝ))
  rw [Real.logb, Real.log_mul hrb.ne' (by positivity), ← mul_div_assoc,
    le_sub_comm, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  linarith

/-- The second conclusion of the dimension estimate uses natural log
units for the bit count, hence the factor log 2 in its numerator. -/
theorem packedGapEventually {ι : Type*} {l : Filter ι} (A H U s : ι → ℕ)
    (hu : Tendsto (fun i => Real.log (U i)) l atTop)
    (hp : ∀ᶠ i in l, 0 < A i ∧ 0 < H i ∧ 0 < U i ∧ s i ≤ U i)
    (hg : Tendsto (fun i => ((s i:ℝ) * Real.log 2 - Real.log (A i) -
      2 * Real.log (H i)) / Real.log (U i)) l atTop) :
    ∀ᶠ i in l, 1 ≤ (s i:ℝ) - 2 * Real.logb 2
      ((packingBound (A i) (max 1 (Nat.sqrt (A i) / (U i)^300)) (s i) : ℝ) * (H i:ℝ)) := by
  filter_upwards [hp, tendsto_atTop.1 hu (7 * Real.log 2), tendsto_atTop.1 hg 601]
    with i hi hU hgain
  have hl : 0 < Real.log (U i) :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos (by norm_num : (1:ℝ) < 2))) hU
  apply packedGap _ _ _ _ hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  linarith [(le_div_iff₀ hl).mp hgain]

end Q484.Tensor
