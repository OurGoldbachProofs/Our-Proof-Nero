import Mathlib

namespace Q484.Smooth

open Matrix

variable {K : Type*} [Field K] {J : ℕ}

/-- Differentiation on polynomial representatives of degree below J. -/
noncomputable def jetDerivative (K : Type*) [Field K] (J : ℕ) :
    Matrix (Fin J) (Fin J) K :=
  Matrix.of fun i j => if j.val = i.val + 1 then (j.val : K) else 0

noncomputable def jetColumn (J : ℕ) (z : K) : Fin J → K :=
  fun i => z ^ i.val / (i.val.factorial : K)

theorem jetDerivative_apply (v : Fin J → K) (i : Fin J) :
    (jetDerivative K J *ᵥ v) i =
      if h : i.val + 1 < J then ((i.val + 1 : ℕ) : K) * v ⟨i.val + 1, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, jetDerivative, Matrix.of_apply]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨i.val + 1, h⟩ : Fin J)]
    · simp
    · intro j _ hj
      have hn : j.val ≠ i.val + 1 := fun he => hj (Fin.ext he)
      simp [hn]
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro j _
    have hn : j.val ≠ i.val + 1 := by omega
    simp [hn]

variable [CharZero K]

/-- Repeated differentiation loses exactly the last r rows of the
    formal eigenvector identity, with the actual output zero there. -/
theorem jetDerivative_pow (z : K) (r : ℕ) (i : Fin J) :
    ((jetDerivative K J ^ r) *ᵥ jetColumn J z) i =
      if i.val + r < J then z ^ r * jetColumn J z i else 0 := by
  induction r generalizing i with
  | zero => simp [i.isLt]
  | succ r ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, jetDerivative_apply]
    split
    next h =>
      rw [ih]
      simp only [Fin.val_mk]
      by_cases hr : i.val + r.succ < J
      · rw [if_pos (show i.val + 1 + r < J by omega), if_pos hr]
        simp only [jetColumn, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have hne : ((i.val + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i.val
        field_simp
        <;> ring
      · rw [if_neg (show ¬ i.val + 1 + r < J by omega), if_neg hr, mul_zero]
    next h =>
      rw [if_neg (show ¬ i.val + r.succ < J by omega)]

theorem jetDerivative_one (z : K) (i : Fin J) :
    (jetDerivative K J *ᵥ jetColumn J z) i =
      if i.val + 1 < J then z * jetColumn J z i else 0 := by
  simpa using jetDerivative_pow z 1 i

theorem jetDerivative_exact {z : K} (hz : z ≠ 0) (r : ℕ) (i : Fin J) :
    ((jetDerivative K J ^ r) *ᵥ jetColumn J z) i = z ^ r * jetColumn J z i ↔
      i.val + r < J := by
  rw [jetDerivative_pow]
  have hf : (i.val.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i.val
  have hn : z ^ r * jetColumn J z i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hz) (div_ne_zero (pow_ne_zero _ hz) hf)
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (Ne.symm hn) (by assumption)

end Q484.Smooth
