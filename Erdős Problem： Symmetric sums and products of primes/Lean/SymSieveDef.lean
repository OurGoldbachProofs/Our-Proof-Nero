import SymStationarySample
open Filter
open scoped Classical
namespace SymPrime
def FiniteSieve : Prop :=
  ∀ (r : ℕ), 0 < r → ∃ C : ℝ, 0 < C ∧
    ∀ (x : Fin r → ℝ) (t : ℝ), 0 < t →
    ∀ (S : Finset (Fin r → ℕ)), (∀ f ∈ S, StrictMono f ∧ ∀ i, 0 < f i) →
    ∀ᶠ N : ℕ in atTop,
      ∑ k ∈ Finset.Ico N (2*N), ((S.filter (fun f => ∀ i, |sample N k (f i)-x i| < t)).card : ℝ)
        ≤ (N:ℝ)*C*t^r
end SymPrime
