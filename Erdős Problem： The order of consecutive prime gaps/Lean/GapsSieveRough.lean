import GapsSieveRoughLoss
import GapsSieveRoughAbs
import GapsSieveQuad
open Finset Filter
open scoped Classical
namespace Gaps.Sieve
noncomputable section

theorem rough_loss (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 0.01 ∧ ∃ w : ℕ, ∀ A : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ (W b : ℕ) (H : Fin K → ℕ), (W:ℝ) ≤ (Real.log N)^A → Good w W N H →
    (∀ i, Nat.Coprime (b+H i) W) →
    (∑ n ∈ Ioc N (2*N), if (∃ i : Fin K, ∃ p : ℕ, p.Prime ∧ p ≤ ⌊(N:ℝ)^c⌋₊ ∧ p ∣ n + H i)
    then (if n ≡ b [MOD W] then raw W N H n else 0) else 0) ≤ ε * ((N:ℝ)/W * varB W N ^K) :=
  rough_loss_of_quad K he (quad_plain K zero_lt_one)

#print axioms rough_loss
#print axioms rough_abs
end
end Gaps.Sieve
