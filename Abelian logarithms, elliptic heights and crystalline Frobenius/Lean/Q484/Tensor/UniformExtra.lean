import Mathlib

namespace Q484.Tensor

set_option exponentiation.threshold 800

variable {X S Y A I a r U V w n fee : ℕ}

theorem uniformExtra_scale (w : ℕ) (hU : 2 ≤ U) (hn : n ≤ U) :
    8 * w * n * U^500 ≤ (U * (w+1))^700 := by
  have hu : 0 < U := by omega
  have h8 : 8 ≤ U^3 := Nat.pow_le_pow_left hU 3
  have hw : w ≤ (w+1)^700 := by
    refine (Nat.le_succ w).trans ?_
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos w) (show 1 ≤ 700 by decide)
  calc
    _ = (8 * n * U^500) * w := by ac_rfl
    _ ≤ (U^3 * U * U^500) * (w+1)^700 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul h8 hn)) hw
    _ ≤ U^700 * (w+1)^700 := by
      rw [← pow_succ, ← pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hu (by decide))
    _ = _ := (mul_pow _ _ _).symm

theorem uniformExtra (hX : X = S * Y) (hS : S ≤ A * I)
    (hsize : (a : ℝ) * r ≤ S * (1 + 1 / (V : ℝ)^700))
    (hV : U ≤ V) (hU : 2 ≤ U) (hw : 8 * w * n * U^500 ≤ V^700)
    (hf : w * n * fee ≤ X / (8 * U^500)) :
    w * n * (fee + (Y * a * r - Y * A * I)) ≤ X / (4 * U^500) := by
  have hu : 0 < U := by omega
  have hv : 0 < V := hu.trans_le hV
  have hgap : (a * r - S) * V^700 ≤ S := by
    by_cases hs : S ≤ a * r
    · rw [mul_add, mul_one, ← mul_div_assoc, mul_one] at hsize
      have hreal := (le_div_iff₀ (by positivity : 0 < (V : ℝ)^700)).mp
        (sub_le_iff_le_add'.mpr hsize)
      rw [← Nat.cast_mul, ← Nat.cast_sub hs] at hreal
      exact_mod_cast hreal
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hs)]
  have hextra : w * n * (Y * a * r - Y * A * I) * (8 * U^500) ≤ X := by
    rw [Nat.mul_assoc Y a, Nat.mul_assoc Y A, ← Nat.mul_sub]
    calc
      _ = (a * r - A * I) * (8 * w * n * U^500) * Y := by ac_rfl
      _ ≤ (a * r - S) * V^700 * Y :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le_sub_left hS _) hw)
      _ ≤ S * Y := Nat.mul_le_mul_right _ hgap
      _ = X := hX.symm
  have hfee := (Nat.le_div_iff_mul_le (by positivity : 0 < 8 * U^500)).mp hf
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4 * U^500)).mpr
  rw [Nat.mul_left_comm] at hfee hextra
  rw [Nat.mul_left_comm, Nat.mul_add (w * n), Nat.add_mul]
  omega

end Q484.Tensor
