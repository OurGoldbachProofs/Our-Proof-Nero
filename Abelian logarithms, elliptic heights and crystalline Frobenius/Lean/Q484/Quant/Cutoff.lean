import Q484.Main.PrimeStability
import Q484.Scales.Primorial

namespace Q484.Quant
open Q484.Main Finset Nat

/-- Excluding the composite endpoint saves two bits in the primorial
bound and pays for the symmetric interval of coefficients. -/
theorem real_window_cutoff {y : ℝ} (hy : 2 ≤ y) :
    ((2 * (∏ p ∈ primeWindowSet ⌊y⌋₊, p) + 1 : ℕ) : ℝ) < (2:ℝ) ^ (4 * y) := by
  let n := ⌊y⌋₊
  have hn : 2 ≤ n := Nat.le_floor (by exact_mod_cast hy)
  have hsub : primeWindowSet n ⊆ (range (2*n - 1 + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hlt,hle,hp'⟩ := primeWindow_mem hp
    have hne : p ≠ 2*n := by
      intro he
      have hd : 2 ∣ p := ⟨n,he⟩
      have hx := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp').mp hd
      omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp'⟩
  have hprod : (∏ p ∈ primeWindowSet n, p) ≤ 4 ^ (2*n - 1) := by
    refine le_trans ?_ (primorial_le_four_pow (2*n - 1))
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun _ hp _ => (mem_filter.mp hp).2.one_lt.le)
  have hlt : 2 * (∏ p ∈ primeWindowSet n, p) + 1 < 2 ^ (4*n) := by
    rw [show 4*n = 2*((2*n-1)+1) by omega, pow_mul, show (2:ℕ)^2 = 4 by norm_num, pow_succ]
    have hp : 0 < (4:ℕ) ^ (2*n-1) := by positivity
    omega
  refine lt_of_lt_of_le (show ((2 * (∏ p ∈ primeWindowSet n, p) + 1 : ℕ) : ℝ) <
      (2:ℝ) ^ (4*n : ℕ) by exact_mod_cast hlt) ?_
  rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith : 0 ≤ y)) (by norm_num))

end Q484.Quant


