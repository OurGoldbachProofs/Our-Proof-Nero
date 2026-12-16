import Mathlib

open Module

namespace Q473Plus.Volume

/-- Splitting the twist into m/q globally generated factors. -/
theorem twist_generated (q : ℕ) (generated : ℕ → ℕ → Prop)
    (trivialBundle : generated 0 0)
    (oneBlock : ∀ t ≤ q, generated q t)
    (tensor : ∀ a b c d, generated a b → generated c d → generated (a+c) (b+d))
    {m j : ℕ} (hdiv : q ∣ m) (hj : j ≤ m) : generated m j := by
  obtain ⟨k, rfl⟩ := hdiv
  induction k generalizing j with
  | zero =>
    rw [Nat.mul_zero] at hj ⊢
    have : j = 0 := by omega
    rwa [this]
  | succ k ih =>
    rw [Nat.mul_succ] at hj ⊢
    have h := tensor _ _ _ _ (ih (j := j - q) (by omega))
      (oneBlock (min j q) (min_le_right _ _))
    rwa [show j - q + min j q = j by omega] at h

/-- Convert the dimension bound into normalized Hilbert contributions
using the same positive scale for source, target and restriction spaces. -/
theorem normalized_section_cost {ι : Type*} [Fintype ι]
    {source target m : ℕ} {cost : ι → ℕ} {scale : ℝ} (hs : 0 ≤ scale)
    (h : source ≤ target + m * ∑ v, cost v)
    {term : ι → ℝ} (hterm : ∀ v, scale * m * cost v ≤ term v) :
    scale * source ≤ scale * target + ∑ v, term v := by
  have h' : (source : ℝ) ≤ (target : ℝ) + m * ∑ v, (cost v : ℝ) := by
    exact_mod_cast h
  have h'' := mul_le_mul_of_nonneg_left h' hs
  rw [mul_add, ← mul_assoc, Finset.mul_sum] at h''
  exact h''.trans (add_le_add le_rfl (Finset.sum_le_sum (fun v _ => hterm v)))

/-- At stage j the restriction maps are composed with multiplication
by the auxiliary sections into the fixed ample spaces W. A section in
their common kernel passes to stage j+1. -/
theorem section_cost {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (V : ℕ → Type*) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, FiniteDimensional K (V j)]
    (W : ι → Type*) [∀ v, AddCommGroup (W v)] [∀ v, Module K (W v)]
    [∀ v, FiniteDimensional K (W v)]
    {P : Type*} [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    (m : ℕ) (restrict : ∀ j, j < m → V j →ₗ[K] (∀ v, W v))
    (next : ∀ j (hj : j < m), LinearMap.ker (restrict j hj) →ₗ[K] V (j + 1))
    (hnext : ∀ j hj, Function.Injective (next j hj))
    (extend : V m →ₗ[K] P) (hextend : Function.Injective extend) :
    finrank K (V 0) ≤ finrank K P + m * ∑ v, finrank K (W v) := by
  classical
  have step (j : ℕ) (hj : j < m) :
      finrank K (V j) ≤ finrank K (V (j + 1)) + ∑ v, finrank K (W v) := by
    have hk := LinearMap.finrank_le_finrank_of_injective (hnext j hj)
    have hr := (LinearMap.range (restrict j hj)).finrank_le
    rw [Module.finrank_pi_fintype] at hr
    rw [← (restrict j hj).finrank_range_add_finrank_ker, add_comm]
    exact Nat.add_le_add hk hr
  have bound (k : ℕ) (hk : k ≤ m) :
      finrank K (V 0) ≤ finrank K (V k) + k * ∑ v, finrank K (W v) := by
    induction k with
    | zero => simp
    | succ j ih =>
      have h := ih (Nat.le_of_succ_le hk)
      have hj := step j hk
      rw [Nat.succ_mul]
      omega
  exact (bound m le_rfl).trans (Nat.add_le_add_right
    (LinearMap.finrank_le_finrank_of_injective hextend) _)

end Q473Plus.Volume
