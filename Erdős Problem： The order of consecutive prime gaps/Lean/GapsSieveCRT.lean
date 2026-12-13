import GapsSieveCRTPlain
import GapsSieveCRTCombineBV
open Finset Filter
namespace Gaps.Sieve

theorem crt_prime_total_of_bv (K A : ℕ)
    (bv : ∀ B : ℕ, ∀ᶠ N : ℕ in atTop,
      ∑ q ∈ Icc 1 ⌊(N:ℝ) ^ (1 / 3 : ℝ)⌋₊, crtError N q ≤ (N:ℝ) / (Real.log N)^B) :
    ∀ᶠ N : ℕ in atTop, ∀ (W b h : ℕ) (H : Fin K → ℕ)
      (D : Finset ((Fin K → ℕ) × (Fin K → ℕ))),
    0 < W → (W:ℝ) ≤ (N:ℝ)^(0.1:ℝ) → (h:ℝ) ≤ Real.log N →
    (b+h).Coprime W → (∀ z ∈ D, tupleFree z) →
    (∀ z ∈ D, ∀ i, (z.1 i).Coprime W ∧ (z.2 i).Coprime W) →
    (∀ z ∈ D, (modulus z:ℝ) ≤ (N:ℝ)^(0.1:ℝ)) →
    (∑ z ∈ D, |(∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] ∧ (n+h).Prime then
        crtFactor H z.1 n * crtFactor H z.2 n else 0) -
      ((Nat.primeCounting (2*N):ℝ) - Nat.primeCounting N)/W.totient * crtMain H (some h) z|) ≤
      (N:ℝ)/(Real.log N)^A := by
  filter_upwards [weighted_error_of_bv K A bv, eventually_ge_atTop 1] with N bound hn
  intro W b h H D hw hW hh hb hz cop sm
  refine le_trans ?_ (bound W h hw hW hh D hz sm)
  apply sum_le_sum
  intro z hd
  apply crt_single_prime H hw (hz z hd) (cop z hd) hb
  have le : (N:ℝ)^(0.1:ℝ) ≤ (N:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (N:ℝ) by exact_mod_cast hn)
      (show (0.1:ℝ) ≤ 1 by norm_num)
  exact_mod_cast (sm z hd).trans le
#print axioms crt_plain_total
#print axioms crt_prime_total_of_bv
end Gaps.Sieve
