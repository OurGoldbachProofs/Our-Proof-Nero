import Mathlib
namespace Q484.MovingCompare

theorem grid_exception_rank {I D X : Type} [Fintype I] [Fintype D] [Fintype X]
    (e : X ≃ I × D) (R : ℝ) (hr : 32 ≤ R) (bad : Finset I)
    (hb : bad.card * ⌊R⌋₊^40 ≤ 2 * Fintype.card I) :
    ((bad.card * Fintype.card D : ℕ) : ℝ) * R^31 ≤ Fintype.card X * (2:ℝ) := by
  have h : 16 ≤ (⌊R⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one R]
  have hf : R ≤ 2 * (⌊R⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one R]
  have ht : (2:ℝ)^31 ≤ (⌊R⌋₊:ℝ)^9 :=
    (show (2:ℝ)^31 ≤ 16^9 by norm_num).trans (pow_le_pow_left₀ (by norm_num) h 9)
  have hpow : R^31 ≤ (⌊R⌋₊:ℝ)^40 := by
    refine (pow_le_pow_left₀ (by linarith : 0 ≤ R) hf 31).trans ?_
    rw [mul_pow,show 40 = 9+31 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  have hcast : (bad.card:ℝ) * (⌊R⌋₊:ℝ)^40 ≤ 2 * Fintype.card I := by exact_mod_cast hb
  rw [Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  calc
    _ = (bad.card:ℝ) * R^31 * Fintype.card D := by ring
    _ ≤ 2 * Fintype.card I * (Fintype.card D:ℝ) := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans hcast) (by positivity)
    _ = _ := by ring

end Q484.MovingCompare
