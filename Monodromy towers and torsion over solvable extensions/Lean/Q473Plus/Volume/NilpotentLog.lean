import Mathlib

namespace Q473Plus.Volume

variable {R : Type} [Ring R] [Algebra ℚ R]

noncomputable def truncatedLog (x : R) (N : ℕ) : R :=
  x + ∑ i ∈ Finset.range N, ((-1 : ℚ) ^ (i + 1) / (i + 2 : ℚ)) • x ^ (i + 2)

theorem nilpotent_log_zero {x : R} (hx : IsNilpotent x) {N : ℕ}
    (hz : truncatedLog x N = 0) : x = 0 := by
  have step (n : ℕ) (hn : x ^ (n + 2) = 0) : x ^ (n + 1) = 0 := by
    have he := congrArg (fun y : R => x ^ n * y) hz
    change x ^ n * truncatedLog x N = x ^ n * 0 at he
    rw [truncatedLog, mul_add, Finset.mul_sum, mul_zero] at he
    have hsum : (∑ i ∈ Finset.range N,
        x ^ n * (((-1 : ℚ) ^ (i + 1) / (i + 2 : ℚ)) • x ^ (i + 2))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [mul_smul_comm, ← pow_add, show n + (i + 2) = n + 2 + i by omega,
        pow_add x (n + 2) i, hn, zero_mul, smul_zero]
    rw [hsum, add_zero, ← pow_succ] at he
    exact he
  obtain ⟨n, hn⟩ := hx
  have h : x ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  clear hn
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (step n h)

theorem quasiunipotent_finite_of_log_zero {G : Type} [Group G] (ρ : G →* R)
    (faithful : Function.Injective ρ) (T : G) (b : ℕ) (hb : 0 < b)
    (hu : IsNilpotent (ρ (T ^ b) - 1)) {N : ℕ}
    (hz : truncatedLog (ρ (T ^ b) - 1) N = 0) : IsOfFinOrder T := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨b, hb, faithful ?_⟩
  rw [map_one]
  exact sub_eq_zero.mp (nilpotent_log_zero hu hz)

end Q473Plus.Volume
