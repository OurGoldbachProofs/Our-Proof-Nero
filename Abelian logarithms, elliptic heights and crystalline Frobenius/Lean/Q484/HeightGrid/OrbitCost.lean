import Q484.Division.Ramification
namespace Q484.Height
open Q484.Division
theorem orbit_field_cost {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsScalarTower ℚ F K] [IsGalois F K]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (m k d : ℕ) [NeZero (m^k)]
    (degree : Module.finrank F K ≤ (m^k)^d)
    (unram : unramifiedOutside F K (S ∪ (m^k).primeFactors))
    (different : fwDifferentBound F K (S ∪ (m^k).primeFactors)) :
    (Module.finrank ℚ K : ℝ) + rootDiscr K ≤ divisionBoundConstant F S * (m:ℝ)^(k*(d+1)) := by
  rw [pow_mul, ← Nat.cast_pow]
  exact division_bound_of_unramified F K S (m^k) d (NeZero.pos _) degree
    inferInstance hS unram different
end Q484.Height
