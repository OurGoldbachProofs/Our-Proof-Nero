import GapsSieveCRTSingle
import GapsSieveCRTCombine
open Finset Filter
namespace Gaps.Sieve

theorem crt_plain_total (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (W b : ℕ) (H : Fin K → ℕ)
      (D : Finset ((Fin K → ℕ) × (Fin K → ℕ))),
    0 < W → (∀ z ∈ D, tupleFree z) →
    (∀ z ∈ D, ∀ i, (z.1 i).Coprime W ∧ (z.2 i).Coprime W) →
    (∀ z ∈ D, (modulus z:ℝ) ≤ (N:ℝ)^(0.91:ℝ)) →
    (∑ z ∈ D, |(∑ n ∈ Ioc N (2*N), if n ≡ b [MOD W] then
      crtFactor H z.1 n * crtFactor H z.2 n else 0) -
      (N:ℝ)/W * crtMain H none z|) ≤ (N:ℝ)^(0.96:ℝ) := by
  filter_upwards [unweighted_error K] with N h
  intro W b H D hw hz cop sm
  exact (sum_le_sum (fun z hd => crt_single_plain H N b hw (hz z hd) (cop z hd))).trans (h D hz sm)

#print axioms crt_plain_total
end Gaps.Sieve
