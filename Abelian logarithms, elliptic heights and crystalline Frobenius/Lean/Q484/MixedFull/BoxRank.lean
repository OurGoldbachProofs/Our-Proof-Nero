import Mathlib
namespace Q484.Mixed

theorem box_rank_decay {a c n : ℕ} {R K : ℝ} (hR : 1 ≤ R)
    (h : a * ⌊R⌋₊^31 ≤ c * n) (hK : (2:ℝ)^30 * c ≤ K) :
    (a:ℝ) ≤ K * (R^30)⁻¹ * n := by
  have hr : 0 < R := by linarith
  have hf : (1:ℝ) ≤ ⌊R⌋₊ := by
    exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ R by simpa using hR))
  have h2 : R ≤ 2 * (⌊R⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one R]
  have h3 : R^30 ≤ (2:ℝ)^30 * (⌊R⌋₊:ℝ)^31 := by
    refine (pow_le_pow_left₀ hr.le h2 30).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hf (by decide : 30 ≤ 31)) (by positivity)
  have h4 : (a:ℝ) * (⌊R⌋₊:ℝ)^31 ≤ (c:ℝ) * n := by exact_mod_cast h
  rw [mul_right_comm, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < R^30)).mpr
  calc
    _ ≤ (a:ℝ) * (2^30 * (⌊R⌋₊:ℝ)^31) := by gcongr
    _ = (2:ℝ)^30 * (a * (⌊R⌋₊:ℝ)^31) := by ring
    _ ≤ (2:ℝ)^30 * (c * (n:ℝ)) := by gcongr
    _ ≤ K * n := by rw [← mul_assoc]; gcongr

end Q484.Mixed
