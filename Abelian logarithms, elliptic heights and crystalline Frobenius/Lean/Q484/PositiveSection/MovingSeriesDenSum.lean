import Mathlib

namespace Q484.PositiveSection
open MvPolynomial
variable {K V I J L : Type*} [Field K] [Fintype I]

theorem movingMatrixDen_mul (A : Matrix J I (MvPolynomial V K))
    (B : Matrix I L (MvPolynomial V K)) (c d : K)
    (ha : ∀ i j a, c * (A i j).coeff a ∈ (integralClosure ℤ K).toSubring)
    (hb : ∀ i j a, d * (B i j).coeff a ∈ (integralClosure ℤ K).toSubring)
    (i : J) (j : L) (a : V →₀ ℕ) :
    c * d * ((A * B) i j).coeff a ∈ (integralClosure ℤ K).toSubring := by
  classical
  let S := (integralClosure ℤ K).toSubring
  rw [Matrix.mul_apply,coeff_sum,Finset.mul_sum]
  apply S.sum_mem
  intro k _
  rw [MvPolynomial.coeff_mul,Finset.mul_sum]
  apply S.sum_mem
  intro b _
  rw [mul_mul_mul_comm]
  exact S.mul_mem (ha i k b.1) (hb k j b.2)

variable [DecidableEq I]

theorem movingMatrixDen_pow (A : Matrix I I (MvPolynomial V K)) (c : ℕ)
    (ha : ∀ i j a, (c : K) * (A i j).coeff a ∈ (integralClosure ℤ K).toSubring)
    (n : ℕ) (i j : I) (a : V →₀ ℕ) :
    (c : K)^n * ((A ^ n) i j).coeff a ∈ (integralClosure ℤ K).toSubring := by
  classical
  induction n generalizing i j a with
  | zero =>
    rw [pow_zero,pow_zero,one_mul,Matrix.one_apply]
    split
    · rw [coeff_one]
      split <;> simp
    · simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact movingMatrixDen_mul _ _ _ _ ih ha i j a

theorem movingSeriesDen_sum (T : ℕ) (A : Matrix I I (MvPolynomial V K)) (c : ℕ)
    (ha : ∀ i j a, (c : K) * (A i j).coeff a ∈ (integralClosure ℤ K).toSubring)
    (i j : I) (a : V →₀ ℕ) :
    ((c^T * T.factorial : ℕ) : K) * ((∑ n ∈ Finset.range T, (MvPolynomial.C ((n.factorial : K)⁻¹) : MvPolynomial V K) • A ^ n) i j).coeff a ∈
      (integralClosure ℤ K).toSubring := by
  classical
  let S := (integralClosure ℤ K).toSubring
  rw [Matrix.sum_apply,coeff_sum,Finset.mul_sum]
  apply S.sum_mem
  intro n hn
  have hle := (Finset.mem_range.mp hn).le
  obtain ⟨q,hq⟩ := Nat.factorial_dvd_factorial hle
  rw [Matrix.smul_apply,smul_eq_mul,coeff_C_mul,hq,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul]
  by_cases hne : (n.factorial : K) = 0
  · simp [hne]
  have he : (c : K)^T = (c : K)^(T-n) * (c : K)^n := by
    rw [← pow_add,Nat.sub_add_cancel hle]
  rw [he]
  have hc : (c : K) ∈ S := by simp [S]
  have hq' : (q : K) ∈ S := by simp [S]
  convert S.mul_mem (S.mul_mem (S.pow_mem hc (T-n)) hq')
    (movingMatrixDen_pow A c ha n i j a) using 1
  field_simp

#print axioms movingSeriesDen_sum
end Q484.PositiveSection

