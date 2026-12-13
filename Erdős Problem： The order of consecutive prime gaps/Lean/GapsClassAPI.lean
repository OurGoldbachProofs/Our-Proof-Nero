import GapsSieveBase
import GapsCRT
open Finset Filter
namespace Gaps

def RoughMoments (m K : ℕ) (c : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in atTop, ∀ h : Fin K → ℕ,
    StrictMono h → Admissible h → (∀ i, (h i:ℝ) ≤ Real.log N) →
    ∃ μ, Moments m N h μ ∧ ∀ n ∈ Ioc N (2*N),
      a*N/Real.log N^K*μ n ≤ 1 ∧ (0 < μ n → ∀ i p, Nat.Prime p →
        p ≤ ⌊(N:ℝ)^c⌋₊ → ¬ p ∣ n+h i)

namespace Sieve
def ClassEstimate (m K w : ℕ) (c C : ℝ) :=
  ∀ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ W b : ℕ, ∀ H : Fin K → ℕ, Good w W N H →
    (W:ℝ) ≤ Real.log N ^ A → (∀ i, Nat.Coprime (b+H i) W) →
    ∃ μ, Moments m N H μ ∧ ∀ n ∈ Finset.Ioc N (2*N),
      μ n ≤ C * W * varB W N ^ K / N ∧
      (0 < μ n → n ≡ b [MOD W] ∧ ∀ i p, Nat.Prime p → p ≤ ⌊(N:ℝ)^c⌋₊ → ¬ p ∣ n+H i)

def Estimates : Prop := ∀ᶠ m : ℕ in atTop, ∀ K : ℕ, 192*m ≤ Real.log K →
  Real.log K ≤ 192*m+2 → ∃ w : ℕ, ∃ c C : ℝ, 0<c ∧ 0<C ∧ ClassEstimate m K w c C

end Sieve
end Gaps
