import GapsClassRough
import GapsDenFinish
import GapsAppMain
open Finset Filter
open scoped Classical
namespace Gaps
namespace Sieve.Estimates
variable (h : Sieve.Estimates)
include h

theorem fixed_separation {k : ℕ} {R : ℝ} (hk : 3 ≤ k) (hR : 1 < R) :
    4*k-6 ≤ Nat.card {π : Equiv.Perm (Fin k) // FixedSep R π} :=
  fixed_of_sieve h.fixed hk hR

theorem three_fixed {R : ℝ} (hR : 1 < R) (π : Equiv.Perm (Fin 3)) : FixedSep R π :=
  three_fixed_of_sieve h.fixed hR π

theorem density {R α : ℝ} (hR : 1 < R) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ π : Equiv.Perm (Fin 3),
      δ * N / Real.log N ≤ (((Ioc N (2*N)).filter
        (Density.Good R π (δ * Real.log N) (α * Real.log N))).card : ℝ) := by
  obtain ⟨m,hm,big⟩ := (h.rough.and (eventually_ge_atTop 21600)).exists
  obtain ⟨B,hB,_,_,lo,hi⟩ := parameters m 0 big
  obtain ⟨_,pos,rough⟩ := hm _ lo hi
  exact Density.finish hB (by omega) pos rough hR hα

theorem factorial : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    k.factorial * Real.exp (-C*k) ≤ (Ffix k : ℝ) :=
  Fac.factorial h.fixed

theorem log_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    |Real.log (F k) - k*Real.log k| ≤ C*k :=
  Fac.log_bound h.fixed

theorem linear {k : ℕ} (hk : 3 ≤ k) : 4*k-6 ≤ F k :=
  (Ffix_linear_of_sieve h.fixed hk).trans (Ffix_le_F _)

#print axioms fixed_separation
#print axioms three_fixed
#print axioms density
#print axioms factorial
#print axioms log_bound
#print axioms linear
end Sieve.Estimates
end Gaps
