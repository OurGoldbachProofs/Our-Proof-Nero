import Mathlib
open MeasureTheory
open scoped ENNReal
namespace SymPrime
theorem grid_round (s D M : ℕ) (v : ℝ) (hv : 0 ≤ v) (le : v ≤ M * (2:ℝ)^(s*D)) :
    ∃ k : Fin ((M+1)*2^(s*(D+1))), |v - k.val * ((2:ℝ)⁻¹)^s| < ((2:ℝ)⁻¹)^s := by
  let k := ⌊v * 2^s⌋₊
  have b := Nat.floor_le (show 0 ≤ v * 2^s by positivity)
  have a := Nat.lt_floor_add_one (v * 2^s)
  have lt : k < (M+1)*2^(s*(D+1)) := by
    have h : (k : ℝ) < ((M:ℝ)+1)*2^(s*(D+1)) := by
      refine b.trans_lt ((mul_le_mul_of_nonneg_right le (show (0:ℝ) ≤ 2^s by positivity)).trans_lt ?_)
      rw [mul_add s D, mul_one, pow_add, mul_assoc]
      exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
    exact_mod_cast h
  refine ⟨⟨k,lt⟩,?_⟩
  change |v - k * ((2:ℝ)⁻¹)^s| < _
  rw [inv_pow, ← div_eq_mul_inv, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr b))]
  rw [sub_lt_iff_lt_add, ← one_div, ← add_div, lt_div_iff₀ (by positivity), add_comm]
  exact a

theorem grid_rate (s D r q M : ℕ) (hr : D+1 < r) :
    ((M:ℝ)+1)*2^(s*(D+1)) * (((q:ℝ)+1)*((2:ℝ)⁻¹)^s)^r ≤
    ((M:ℝ)+1)*((q:ℝ)+1)^r * ((2:ℝ)⁻¹)^s := by
  rw [mul_pow,inv_pow, inv_pow, ← pow_mul]
  calc
    _ = ((M:ℝ)+1)*((q:ℝ)+1)^r * (2^(s*(D+1)) / 2^(s*r)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by simpa [mul_add] using Nat.mul_le_mul_left s hr)
end SymPrime
