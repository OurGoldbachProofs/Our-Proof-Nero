import Mathlib

namespace Q484.Quant

open Filter Topology

/-- The final precision choice in the bounded-degree measure.
Taking the two perturbations equal suffices. -/
theorem exists_precision_parameters {k E : ℝ} {u : ℕ}
    (hE : k ^ (u - 1) * (Nat.factorial (u - 1) : ℝ) < E) :
    ∃ θ ε : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < ε ∧
      ((1 + θ) * k + ε) ^ (u - 1) * (Nat.factorial (u - 1) : ℝ) < E := by
  have hc : Continuous (fun t : ℝ =>
      ((1 + t) * k + t) ^ (u - 1) * (Nat.factorial (u - 1) : ℝ)) := by
    fun_prop
  have hs : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ((1 + t) * k + t) ^ (u - 1) * (Nat.factorial (u - 1) : ℝ) < E :=
    (hc.continuousAt.continuousWithinAt.tendsto).eventually
      (gt_mem_nhds (by simpa using hE))
  have hu : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht', h⟩ := (hp.and (hu.and hs)).exists
  exact ⟨t, t, ht, ht', ht, h⟩

/-- Starting at any stage, the remaining factors are n, n-1, ..., 1. -/
theorem recurrence_tail {y : ℕ → ℝ} {c : ℝ} {j n : ℕ}
    (hy : 0 ≤ y j)
    (step : ∀ i < n, y (j + (i + 1)) = (y (j + i)) ^ (c * ((n - i : ℕ) : ℝ))) :
    y (j + n) = (y j) ^ (c ^ n * (Nat.factorial n : ℝ)) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have hfirst : y (j + 1) = (y j) ^ (c * ((n + 1 : ℕ) : ℝ)) := by
      simpa using step 0 (Nat.succ_pos n)
    have hnext : 0 ≤ y (j + 1) := hfirst.symm ▸ Real.rpow_nonneg hy _
    have hrest : ∀ i < n, y (j + 1 + (i + 1)) =
        (y (j + 1 + i)) ^ (c * ((n - i : ℕ) : ℝ)) := by
      intro i hi
      convert step (i + 1) (Nat.succ_lt_succ hi) using 1 <;>
        simp only [Nat.succ_sub_succ_eq_sub, Nat.add_comm,
          Nat.add_left_comm]
    rw [show j + n.succ = j + 1 + n by omega, ih hnext hrest, hfirst,
      ← Real.rpow_mul hy, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    congr 1
    ring

/-- Closed formula at the last stage of the stopping recurrence. -/
theorem recurrence_last {y : ℕ → ℝ} {c : ℝ} {u : ℕ}
    (hy : 0 ≤ y 0)
    (step : ∀ j, 1 ≤ j → j < u → y j = (y (j - 1)) ^ (c * ((u - j : ℕ) : ℝ))) :
    y (u - 1) = (y 0) ^ (c ^ (u - 1) * (Nat.factorial (u - 1) : ℝ)) := by
  have hs : ∀ i < u - 1, y (0 + (i + 1)) =
      (y (0 + i)) ^ (c * ((u - 1 - i : ℕ) : ℝ)) := by
    intro i hi
    simpa only [Nat.zero_add, Nat.add_sub_cancel,
      show u - (i + 1) = u - 1 - i by omega] using step (i + 1) (by omega) (by omega)
  simpa only [Nat.zero_add] using recurrence_tail hy hs

end Q484.Quant
