import GapsPositions
import GapsReal
import GapsBV

open Finset Filter
open scoped Classical
namespace Gaps

/-- The uniform class estimates are consequences of the ordinary
Bombieri–Vinogradov theorem. -/
theorem sieve_moments : Sieve.Estimates :=
  sieve_from_bv bombieriVinogradov

/-- Theorem 3.2. Distinct orders with one fixed separated integer vector. -/
theorem fixed_separation {k : ℕ} {R : ℝ} (hk : 3 ≤ k) (hR : 1 < R) :
    4*k-6 ≤ Nat.card {π : Equiv.Perm (Fin k) // FixedSep R π} :=
  sieve_moments.fixed_separation hk hR

/-- All six permutations, with recurrence expressed using the nth prime. -/
theorem three_fixed {R : ℝ} (hR : 1 < R) (π : Equiv.Perm (Fin 3)) :
    ∃ d : Fin 3 → ℕ, HasOrder d π ∧ Separated R d ∧
      {n : ℕ | d = fun i : Fin 3 =>
        Nat.nth Nat.Prime (n+i.val+1) - Nat.nth Nat.Prime (n+i.val)}.Infinite :=
  sieve_moments.three_fixed_indices hR π

/-- Theorem 4.4. A single constant works for all six orders and both lower bounds. -/
theorem positive_density {R α : ℝ} (hR : 1 < R) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ π : Equiv.Perm (Fin 3),
      δ * N / Real.log N ≤ (((Ioc N (2*N)).filter
        (Density.Good R π (δ * Real.log N) (α * Real.log N))).card : ℝ) :=
  sieve_moments.density hR hα

theorem positive_index_density {R : ℝ} (hR : 1 < R) (π : Equiv.Perm (Fin 3)) :
    0 < liminf (fun n : ℕ => (((range n).filter (Density.GoodIndex R π)).card : ℝ) / n) atTop :=
  sieve_moments.positive_index_density hR π

/-- Theorem 5.2. Factorial lower bound for fixed recurring orders. -/
theorem factorial_lower : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    k.factorial * Real.exp (-C*k) ≤ (Ffix k : ℝ) := sieve_moments.factorial

theorem log_growth : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    |Real.log (F k) - k*Real.log k| ≤ C*k := sieve_moments.log_bound

theorem dyadic_example : ∀ᶠ r : ℕ in atTop, ∀ k : ℕ, k = 216*2^r →
    (216 / Real.exp 3 * 2^(r-1537))^k ≤ (Ffix k : ℝ) ∧
    (2:ℝ)^((r-1534)*k) < (216 / Real.exp 3 * 2^(r-1537))^k :=
  Fac.dyadic_eventual sieve_moments.fixed

theorem comparison {k : ℕ} (hk : 3 ≤ k) :
    ∃ D, GapsApp.Growth D ∧ (∀ j, GapsApp.Dense (GapsApp.good D j)) ∧
      (GapsApp.permRecurrent D k).ncard < F k ∧ (GapsApp.permOccurs D k).ncard < F k :=
  sieve_moments.more_than_minimum hk

theorem six_orders : Ffix 3 = 6 ∧ F 3 = 6 := sieve_moments.all_six

theorem positive_density_real {R α : ℝ} (hR : 1 < R) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ π : Equiv.Perm (Fin 3),
      c * X / Real.log X ≤ (((Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter
        (Density.Good R π (c * Real.log X) (α * Real.log X))).card : ℝ) :=
  sieve_moments.real_density hR hα

theorem uniform_sieve : Sieve.UniformEstimates := Sieve.uniform_from_bv bombieriVinogradov

theorem fixed_moments (D : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ K : ℕ, |Real.log K / 64 - 3*m| ≤ D → FixedMoments m K :=
  uniform_sieve.fixed D

#print axioms uniform_sieve
#print axioms fixed_moments
#print axioms Sieve.UniformEstimates.weights
#print axioms Overlap.estimates_modulus
#print axioms Density.transfer_all
#print axioms Fac.select_positions
#print axioms singular_mean_real
#print axioms positive_density_real
#print axioms six_orders
#print axioms sieve_moments
#print axioms fixed_separation
#print axioms three_fixed
#print axioms positive_density
#print axioms positive_index_density
#print axioms factorial_lower
#print axioms log_growth
#print axioms dyadic_example
#print axioms comparison
#print axioms GapsApp.comparison_perm
#print axioms GapsApp.strengthened_perm
end Gaps
