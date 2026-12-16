import Q484.Criterion.PowerInterpolation

namespace Q484.Criterion

open Polynomial

/-- Section 13. Apply interpolation separately to each chain. The
remaining output-set sum bound is taken at the same placement and
the supremum is taken only after bounding the whole decomposition. -/
theorem modelBound {J L A : Type*} [Nonempty A] [Fintype L]
    (p : L → J → ℂ[X]) (e : L → ℕ)
    (hp : ∀ l j, (p l j).natDegree ≤ e l)
    (P : A → (J → ℂ) → ℝ) (base D overhead : ℝ) (hD : 0 ≤ D)
    (main : ∀ a l, ∀ x : ℂ, x ≠ 0 → P a (fun j => (p l j).eval x) ≤ base)
    (power : ∀ a l, ∀ n : ℕ, 0 < n → ∀ v c : Fin (n * e l + 1) → ℂ,
      (∀ i, P a (fun j => (p l j).eval (v i)) ≤ base) →
      (∀ x : Fin n → J, (∏ j, (p l (x j)).eval 0) =
        ∑ i, c i * ∏ j, (p l (x j)).eval (v i)) →
      (n : ℝ) * P a (fun j => (p l j).eval 0) ≤
        n * base + D * Real.log ((n : ℝ) * e l + 1))
    (Z : J → ℂ) (c : L → ℂ)
    (decomp : Z = ∑ l, c l • (fun j => (p l j).eval 0))
    (sumBound : ∀ a, ∀ T : L → J → ℂ, (∀ l, P a (T l) ≤ base) →
      P a (∑ l, c l • T l) ≤ base + overhead) :
    (⨆ a, P a Z) ≤ base + overhead := by
  rw [decomp]
  apply ciSup_le
  intro a
  apply sumBound
  intro l
  exact costAtZero (p l) (e l) (hp l) (P a) base D hD (main a l) (power a l)

end Q484.Criterion
