import GapsBVInterface
import BombieriVinogradov.Assembly.PrimeCountingConversion.Main
open Finset Filter
namespace Gaps
theorem bombieriVinogradov : BombieriVinogradov :=
  BombieriVinogradov.PrimeCountingConversion.weighted_to_prime_counting

theorem bv (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ (1/3 : ℝ)⌋₊, ⨆ a : (ZMod q)ˣ,
      |((Real.primeCountingZMod (2 * N : ℝ) q a : ℝ) - Real.primeCountingZMod (N : ℝ) q a) -
       ((Nat.primeCounting (2*N) : ℝ) - Nat.primeCounting N) / q.totient| ≤
      (N : ℝ) / (Real.log N)^A :=
  bv_of_bv bombieriVinogradov A
#print axioms bv
end Gaps
