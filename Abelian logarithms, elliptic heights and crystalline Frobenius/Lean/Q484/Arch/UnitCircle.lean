import Mathlib

/-! The one-variable coefficient estimate in the trace argument, lines 861–868.
An exact finite Fourier average suffices, including for the constant term. -/
namespace Q484.Arch

private theorem unitCircle_orthogonal {N k j : ℕ} {w : ℂ}
    (hw : IsPrimitiveRoot w N) (hk : k < N) (hj : j < N) :
    (∑ t ∈ Finset.range N, (w ^ j / w ^ k) ^ t) =
      if j = k then (N : ℂ) else 0 := by
  have hwk : w ^ k ≠ 0 := pow_ne_zero _ (hw.ne_zero (Nat.ne_zero_of_lt hk))
  split
  · next he => subst j; simp [div_self hwk]
  · next he =>
      have hne : w ^ j / w ^ k ≠ 1 := fun h =>
        he (hw.pow_inj hj hk ((div_eq_one_iff_eq hwk).mp h))
      have hpow : (w ^ j / w ^ k) ^ N = 1 := by
        rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j N, Nat.mul_comm k N,
          pow_mul, pow_mul, hw.pow_eq_one, one_pow, one_pow, div_one]
      rw [geom_sum_eq hne, hpow, sub_self, zero_div]

theorem unitCircle_extract (c : ℕ → ℂ) {N k : ℕ} {w : ℂ}
    (hw : IsPrimitiveRoot w N) (hk : k < N) :
    (∑ t ∈ Finset.range N, (∑ j ∈ Finset.range N, c j * (w ^ t) ^ j) /
      (w ^ t) ^ k) = c k * N := by
  simp only [Finset.sum_div]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
  · have he (t : ℕ) : c k * (w ^ t) ^ k / (w ^ t) ^ k = c k := by
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ (hw.ne_zero (Nat.ne_zero_of_lt hk))))
    simp [he, mul_comm]
  · intro j hj hjk
    have he (t : ℕ) : c j * (w ^ t) ^ j / (w ^ t) ^ k =
        c j * (w ^ j / w ^ k) ^ t := by
      rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm t j, Nat.mul_comm t k,
        pow_mul, pow_mul, mul_div_assoc]
    simp only [he, ← Finset.mul_sum, unitCircle_orthogonal hw hk (Finset.mem_range.mp hj),
      if_neg hjk, mul_zero]

theorem unitCircle_coeff_le (c : ℕ → ℂ) {N k : ℕ} {B : ℝ} (hk : k < N)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ j ∈ Finset.range N, c j * z ^ j‖ ≤ B) :
    ‖c k‖ ≤ B := by
  have hN : N ≠ 0 := Nat.ne_zero_of_lt hk
  obtain ⟨w, hw⟩ : ∃ w : ℂ, IsPrimitiveRoot w N := ⟨_, Complex.isPrimitiveRoot_exp N hN⟩
  have ht (t : ℕ) : ‖w ^ t‖ = 1 := by rw [norm_pow, hw.norm'_eq_one hN, one_pow]
  have hpos : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  apply le_of_mul_le_mul_right _ hpos
  rw [← Complex.norm_natCast N, ← norm_mul, ← unitCircle_extract c hw hk]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ Finset.range N, B := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [norm_div, norm_pow, ht, one_pow, div_one]
      exact h _ (ht t)
    _ = B * ‖(N : ℂ)‖ := by simp [mul_comm]

end Q484.Arch
