import Mathlib

namespace Gaps.Sieve
open Finset

theorem smooth_hasSum {D : ℕ} (hD : D ≠ 0) :
    HasSum (fun n : ℕ => if n ≠ 0 ∧ n.primeFactors ⊆ D.primeFactors then (n:ℝ)⁻¹ else 0)
      ((D : ℝ) / D.totient) := by
  let f : ℕ →* ℝ := ⟨⟨fun n => (n:ℝ)⁻¹, by simp⟩, by intros; simp [mul_comm]⟩
  have small : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    small D.primeFactors).2
  rw [filter_true_of_mem (fun p hp => (Nat.mem_primeFactors.mp hp).1), prod_inv_distrib] at h
  have prod : (D.totient : ℝ) = D * ∏ p ∈ D.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa only [map_mul,map_prod,map_natCast,map_sub,map_one,map_inv₀] using
      congrArg (algebraMap ℚ ℝ) (Nat.totient_eq_mul_prod_factors D)
  rw [prod, div_mul_eq_div_div, div_self (by exact_mod_cast hD : (D:ℝ) ≠ 0), one_div]
  have eq : (fun n : ℕ => if n ≠ 0 ∧ n.primeFactors ⊆ D.primeFactors then (n:ℝ)⁻¹ else 0) =
      (Nat.factoredNumbers D.primeFactors).indicator (fun n : ℕ => (n:ℝ)⁻¹) := by
    ext n
    simp only [Set.indicator, Nat.mem_factoredNumbers, Finset.subset_iff,
      Nat.mem_primeFactors_iff_mem_primeFactorsList]
  rw [eq, ← hasSum_subtype_iff_indicator]
  exact h

#print axioms smooth_hasSum
end Gaps.Sieve
