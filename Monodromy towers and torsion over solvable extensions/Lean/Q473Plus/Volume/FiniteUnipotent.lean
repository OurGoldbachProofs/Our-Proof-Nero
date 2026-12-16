import Q473Plus.Volume.LogCoordinates

namespace Q473Plus.Volume

variable {R G : Type} [Ring R] [Algebra ℚ R] [Group G]

theorem finite_unipotent_identity {A : R} (hu : IsNilpotent (A - 1))
    {k : ℕ} (hk : 0 < k) (he : A ^ k = 1) : A = 1 := by
  have step (n : ℕ) (hn : (A - 1) ^ (n + 2) = 0) :
      (A - 1) ^ (n + 1) = 0 := by
    have fixed : (A - 1) ^ (n + 1) * A = (A - 1) ^ (n + 1) := by
      rw [pow_succ, mul_sub, mul_one] at hn
      exact sub_eq_zero.mp hn
    have affine (j : ℕ) : (A - 1) ^ n * A ^ j =
        (A - 1) ^ n + j • (A - 1) ^ (n + 1) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ A, ← mul_assoc, ih, add_mul, smul_mul_assoc, fixed, succ_nsmul,
          pow_succ (A - 1) n, mul_sub, mul_one]
        abel
    have hz := affine k
    rw [he, mul_one] at hz
    have h : k • (A - 1) ^ (n + 1) = 0 := add_left_cancel (hz.symm.trans (add_zero _).symm)
    have hh : (k : ℚ) • (A - 1) ^ (n + 1) = 0 := by
      rw [Nat.cast_smul_eq_nsmul]
      exact h
    exact (smul_eq_zero.mp hh).resolve_left (by exact_mod_cast hk.ne')
  obtain ⟨n, hn⟩ := hu
  have h : (A - 1) ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  clear hn
  induction n with
  | zero => exact sub_eq_zero.mp (by simpa using h)
  | succ n ih => exact ih (step n h)

theorem rayLog_zero_of_finite (ρ : G →* R) {T : G} (hf : IsOfFinOrder T)
    {b : ℕ} (hu : IsNilpotent (ρ (T ^ b) - 1)) (N : ℕ) : rayLog ρ T b N = 0 := by
  obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have he : ρ (T ^ b) ^ k = 1 := by
    rw [← map_pow, ← pow_mul, Nat.mul_comm, pow_mul, h, one_pow, map_one]
  simp [rayLog, truncatedLog, finite_unipotent_identity hu hk he]

end Q473Plus.Volume
