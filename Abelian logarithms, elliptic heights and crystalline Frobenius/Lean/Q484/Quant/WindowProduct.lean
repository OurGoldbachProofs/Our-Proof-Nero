import Q484.Quant.Pool
import Q484.Scales.Primorial

namespace Q484.Quant
open Filter Finset Q484.Main

/-- Bounds for the same prime product used in the quantitative shear test. -/
theorem window_product :
    ∀ᶠ y : ℝ in atTop,
      let P := primeWindowSet ⌊y⌋₊
      let Λ := ((∏ p ∈ P, p : ℕ) : ℝ)
      0 < Λ ∧ Real.log 2 / 40 * y ≤ Real.log Λ ∧ Real.log Λ ≤ 3 * y := by
  filter_upwards [real_prime_window, eventually_ge_atTop (2 : ℝ)] with y hw hy
  intro P Λ
  obtain ⟨hc, _, hp⟩ := hw
  have hy1 : 1 < y := by linarith
  have hy0 := zero_lt_one.trans hy1
  have hpos (p : ℕ) (h : p ∈ P) : 0 < (p : ℝ) := hy0.trans (hp p h).1
  refine ⟨?_, ?_, ?_⟩
  · unfold Λ
    rw [Nat.cast_prod]
    exact Finset.prod_pos hpos
  · unfold Λ
    rw [Nat.cast_prod, Real.log_prod (fun p h => (hpos p h).ne')]
    refine ((div_le_iff₀ (Real.log_pos hy1)).mp hc).trans ?_
    simpa only [sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := P) (fun p h => Real.log_le_log hy0 (hp p h).1.le))
  · have hf : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; exact hy)
    have hu := (Q484.Scales.log_prime_product_bounds (P := P) hf
      (fun p h => ⟨(primeWindow_mem h).1.le, (primeWindow_mem h).2.1⟩)
      (fun p h => (hp p h).2.2)).2
    have h4 : Real.log 4 ≤ 3 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    refine hu.trans ?_
    have hn := Nat.floor_le hy0.le
    linarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg ⌊y⌋₊ : (0 : ℝ) ≤ _)]

end Q484.Quant
