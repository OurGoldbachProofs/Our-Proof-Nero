import Mathlib

namespace Q484.Smooth

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

/-- Second coupling in lines 484–495. -/
noncomputable def expDen_trunc (A : Matrix ι ι K) (T : ℕ) : Matrix ι ι K :=
  ∑ n ∈ Finset.range T, (n.factorial : K)⁻¹ • (A ^ n)

private theorem expDen_mul (S : Subring K) (A B : Matrix ι ι K) (a b : K)
    (ha : ∀ i j, a * A i j ∈ S) (hb : ∀ i j, b * B i j ∈ S) (i j : ι) :
    a * b * (A * B) i j ∈ S := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply S.sum_mem
  intro k _
  rw [mul_mul_mul_comm]
  exact S.mul_mem (ha i k) (hb k j)

private theorem expDen_pow (S : Subring K) (A : Matrix ι ι K) (c : ℕ)
    (ha : ∀ i j, (c : K) * A i j ∈ S) (n : ℕ) (i j : ι) :
    (c : K) ^ n * (A ^ n) i j ∈ S := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, Matrix.one_apply]
    split
    · exact S.one_mem
    · exact S.zero_mem
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact expDen_mul S _ _ _ _ ih ha i j

theorem expDen_clear (S : Subring K) (A : Matrix ι ι K) (c T : ℕ)
    (ha : ∀ i j, (c : K) * A i j ∈ S) (i j : ι) :
    (c : K) ^ T * (T.factorial : K) * expDen_trunc A T i j ∈ S := by
  rw [expDen_trunc, Matrix.sum_apply, Finset.mul_sum]
  apply S.sum_mem
  intro n hn
  have hle := (Finset.mem_range.mp hn).le
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hle
  rw [Matrix.smul_apply, smul_eq_mul, hq, Nat.cast_mul]
  have hne : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have he : (c : K) ^ T = (c : K) ^ (T - n) * (c : K) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [he]
  have natmem : ∀ r : ℕ, (r : K) ∈ S := by
    intro r
    induction r with
    | zero => simpa using S.zero_mem
    | succ r ih => simpa using S.add_mem ih S.one_mem
  convert S.mul_mem (S.mul_mem (S.pow_mem (natmem c) (T - n))
    (natmem q)) (expDen_pow S A c ha n i j) using 1
  field_simp
  <;> ring

/-- U includes the integral Fourier phase. D clears the inverse transform V. -/
theorem expDen_fourier (S : Subring K) (U A V : Matrix ι ι K) (D c T : ℕ)
    (hu : ∀ i j, U i j ∈ S) (ha : ∀ i j, (c : K) * A i j ∈ S)
    (hv : ∀ i j, (D : K) * V i j ∈ S) (i j : ι) :
    (D : K) * (c : K) ^ T * (T.factorial : K) *
      (U * expDen_trunc A T * V) i j ∈ S := by
  have h := expDen_mul S U (expDen_trunc A T) 1
    ((c : K) ^ T * (T.factorial : K)) (by simpa using hu) (expDen_clear S A c T ha)
  convert expDen_mul S _ V _ _ h hv i j using 1
  ring

theorem expDen_root {z : K} {N : ℕ} (hN : N ≠ 0) (hz : z ^ N = 1) :
    z ∈ (integralClosure ℤ K).toSubring := by
  change IsIntegral ℤ z
  refine ⟨Polynomial.X ^ N - Polynomial.C (1 : ℤ),
    Polynomial.monic_X_pow_sub_C _ hN, ?_⟩
  simp [hz]

end Q484.Smooth
