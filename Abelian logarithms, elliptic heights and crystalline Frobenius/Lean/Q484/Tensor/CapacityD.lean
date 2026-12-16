import Q484.Scales.Dyadic
import Q484.Smooth.SliceDimension

namespace Q484.Tensor
open Q484.Smooth Q484.Scales Real

theorem capacity_grid_side (m k : ℕ) :
    ((m^k / 2^gridS k m : ℕ):ℝ) ≤ 2 * smoothR m ^ 20 := by
  have hr := smoothR_pos m
  have hx : (m:ℝ)^k / smoothR m^20 ≤ (2:ℝ)^gridS k m * 2 := by
    rcases (show 0 ≤ (m:ℝ)^k / smoothR m^20 by positivity).eq_or_lt with h | h
    · rw [← h]
      positivity
    have hlog : logb 2 ((m:ℝ)^k / smoothR m^20) ≤ (gridS k m:ℝ) + 1 :=
      (Nat.lt_floor_add_one _).le
    have he := (Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) h).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog)
    rwa [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast, Real.rpow_one] at he
  have hn : ((m^k / 2^gridS k m : ℕ):ℝ) * (2:ℝ)^gridS k m ≤ (m:ℝ)^k := by
    exact_mod_cast Nat.div_mul_le_self (m^k) (2^gridS k m)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^gridS k m)
  exact hn.trans (((div_le_iff₀ (pow_pos hr 20)).mp hx).trans_eq (by ring))

theorem capacity_d (b full m₂ k : ℕ) {d H₁ : ℕ}
    (data : Fin d ≃ sliceData H₁ (b*full) (m₂^k) (gridS k m₂))
    (hd : 0 < d) (hh : 0 < H₁) :
    log d ≤ log H₁ + ((b*full:ℕ):ℝ) * (log 2 + 20 * log (smoothR m₂)) := by
  have he := Fintype.card_congr data
  simp only [sliceData, Fintype.card_fin, Fintype.card_prod, Fintype.card_fun] at he
  have hv : (d:ℝ) ≤ (H₁:ℝ) * (2 * smoothR m₂^20)^(b*full) := by
    rw [he, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (capacity_grid_side m₂ k) _) (by positivity)
  have hr := smoothR_pos m₂
  have h := Real.log_le_log (show 0 < (d:ℝ) by exact_mod_cast hd) hv
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

end Q484.Tensor
