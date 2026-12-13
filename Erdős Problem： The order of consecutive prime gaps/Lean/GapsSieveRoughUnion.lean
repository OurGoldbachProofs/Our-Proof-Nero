import GapsSieveRoughUnionAux
import GapsSieveRoughLog
open Finset Filter
open scoped Classical
namespace Gaps.Sieve

theorem rough_union_at (K : ℕ) (C ε c : ℝ) (hC : 0 ≤ C) (he : 0 < ε)
    (hc : 0 < c) (hc' : c ≤ 0.01) (small : 2*K*C*c^2 ≤ ε/2) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (H : Fin K → ℕ) (w : ℕ → ℝ) (R : ℝ),
      (∀ n, 0 ≤ w n) → (N:ℝ)^(0.99:ℝ) ≤ R →
      (∀ i : Fin K, ∀ p : ℕ, p.Prime → p ≤ ⌊(N:ℝ)^c⌋₊ →
        (∑ n ∈ Ioc N (2*N), if p ∣ n + H i then w n else 0) ≤
          C * (Real.log p / Real.log N)^2 / p * R + (N:ℝ)^(0.97:ℝ)) →
      (∑ n ∈ Ioc N (2*N), if (∃ i : Fin K, ∃ p : ℕ, p.Prime ∧ p ≤ ⌊(N:ℝ)^c⌋₊ ∧ p ∣ n + H i)
        then w n else 0) ≤ ε*R :=
  rough_union_at_aux K C ε c hC he hc' small (fun _ hn => rough_log_sum hn hc.le)

theorem rough_union (K : ℕ) (C ε : ℝ) (hC : 0 ≤ C) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 0.01 ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ (H : Fin K → ℕ) (w : ℕ → ℝ) (R : ℝ),
      (∀ n, 0 ≤ w n) → (N:ℝ)^(0.99:ℝ) ≤ R →
      (∀ i : Fin K, ∀ p : ℕ, p.Prime → p ≤ ⌊(N:ℝ)^c⌋₊ →
        (∑ n ∈ Ioc N (2*N), if p ∣ n + H i then w n else 0) ≤
          C * (Real.log p / Real.log N)^2 / p * R + (N:ℝ)^(0.97:ℝ)) →
      (∑ n ∈ Ioc N (2*N), if (∃ i : Fin K, ∃ p : ℕ, p.Prime ∧ p ≤ ⌊(N:ℝ)^c⌋₊ ∧ p ∣ n + H i)
        then w n else 0) ≤ ε*R := by
  let c := min 0.01 (ε/2 / (2*K*C+1))
  have hc : 0 < c := by unfold c; positivity
  have upper : c ≤ 0.01 := min_le_left _ _
  have bound : (2*K*C+1) * c ≤ ε/2 :=
    (le_div_iff₀' (by positivity : 0 < 2*(K:ℝ)*C+1)).mp (min_le_right _ _)
  have small : 2*K*C*c^2 ≤ ε/2 := by
    have sq : c^2 ≤ c := by nlinarith
    exact (mul_le_mul (show 2*K*C ≤ 2*K*C+1 by linarith) sq (by positivity)
      (by positivity)).trans bound
  exact ⟨c,hc,upper,rough_union_at K C ε c hC he hc upper small⟩

#print axioms rough_union
end Gaps.Sieve
