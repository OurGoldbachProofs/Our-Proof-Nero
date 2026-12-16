import Q484.Criterion.ModelBound

namespace Q484.Criterion

open Polynomial

/-- A polynomial decomposition on a fixed output set. The two sum
inequalities and the nonzero-parameter network bound refer to individual
systems, before taking the supremum. -/
structure ModelData (J : Type) (Z : J → ℝ) (z base overhead : ℝ) where
  L : Type
  A : Type
  [nonemptyA : Nonempty A]
  [finiteL : Fintype L]
  p : L → J → ℂ[X]
  e : L → ℕ
  hp : ∀ l j, (p l j).natDegree ≤ e l
  P : A → (J → ℂ) → ℝ
  D : ℝ
  hD : 0 ≤ D
  main : ∀ a l, ∀ x : ℂ, x ≠ 0 → P a (fun j => (p l j).eval x) ≤ base
  power : ∀ a l, ∀ n : ℕ, 0 < n → ∀ v c : Fin (n * e l + 1) → ℂ,
      (∀ i, P a (fun j => (p l j).eval (v i)) ≤ base) →
      (∀ x : Fin n → J, (∏ j, (p l (x j)).eval 0) =
        ∑ i, c i * ∏ j, (p l (x j)).eval (v i)) →
      (n : ℝ) * P a (fun j => (p l j).eval 0) ≤
        n * base + D * Real.log ((n : ℝ) * e l + 1)
  c : L → ℂ
  decomp : (fun j => (Z j : ℂ)) = ∑ l, c l • (fun j => (p l j).eval 0)
  sumBound : ∀ a, ∀ T : L → J → ℂ, (∀ l, P a (T l) ≤ base) →
      P a (∑ l, c l • T l) ≤ base + overhead
  value : z = ⨆ a, P a (fun j => (Z j : ℂ))

theorem ModelData.bound {J : Type} {Z : J → ℝ} {z base overhead : ℝ}
    (M : ModelData J Z z base overhead) : z ≤ base + overhead := by
  letI := M.nonemptyA
  letI := M.finiteL
  rw [M.value]
  exact modelBound M.p M.e M.hp M.P base M.D overhead M.hD M.main M.power
    _ M.c M.decomp M.sumBound

end Q484.Criterion
