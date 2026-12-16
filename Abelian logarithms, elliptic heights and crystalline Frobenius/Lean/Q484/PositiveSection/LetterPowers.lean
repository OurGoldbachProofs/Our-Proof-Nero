import Mathlib

namespace Q484.PositiveSection
open Filter

theorem letterPowers (g K : ℕ) (hk : 0 < K) :
    ∀ᶠ M : ℕ in Filter.atTop, (M : ℝ)^g ≤ (2 : ℝ)^(M/K) := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) g
    (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h.def (by positivity : 0 < ((2 * (K : ℝ))^g)⁻¹))
  filter_upwards [eventually_ge_atTop (N * K), eventually_ge_atTop (2 * K)] with M hM ht
  have hq : M ≤ 2 * K * (M / K) := by
    have hmod := Nat.mod_lt M hk
    have he := Nat.mod_add_div M K
    rw [mul_assoc]
    omega
  have hq' : (M : ℝ) ≤ 2 * (K : ℝ) * ((M / K : ℕ) : ℝ) := by exact_mod_cast hq
  have hu := hN (M / K) ((Nat.le_div_iff_mul_le hk).2 hM)
  change ‖((M / K : ℕ) : ℝ)^g‖ ≤ ((2 * (K : ℝ))^g)⁻¹ * ‖(2 : ℝ)^(M / K)‖ at hu
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hu
  refine (pow_le_pow_left₀ (by positivity) hq' g).trans ?_
  rw [mul_pow]
  exact (le_inv_mul_iff₀ (by positivity : 0 < (2 * (K : ℝ))^g)).mp hu

end Q484.PositiveSection
