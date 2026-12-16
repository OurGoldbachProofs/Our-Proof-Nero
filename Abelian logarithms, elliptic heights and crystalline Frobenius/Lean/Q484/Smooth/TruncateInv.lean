import Q484.Smooth.ExpDen

namespace Q484.Smooth

open Finset

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

private noncomputable def flux (A : Matrix ι ι K) (i j : ℕ) : Matrix ι ι K :=
  (((-1 : K) ^ j / ((i.factorial : K) * j.factorial * (i + j + 1 : ℕ))) •
    A ^ (i + j + 1))

private theorem splitTerm (A : Matrix ι ι K) (i j : ℕ) :
    ((i.factorial : K)⁻¹ • A ^ i) * ((j.factorial : K)⁻¹ • (-A) ^ j) =
      (if i = 0 ∧ j = 0 then 1 else 0) +
      (if i = 0 then 0 else flux A (i - 1) j) -
      (if j = 0 then 0 else flux A i (j - 1)) := by
  have negA : -A = (-1 : K) • A := by simp
  rw [negA, smul_pow, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    ← pow_add, smul_smul, smul_smul]
  cases i <;> cases j
  · simp
  · rename_i j
    simp only [flux, Nat.factorial_succ, Nat.factorial_zero,
      Nat.succ_sub_one, Nat.succ_ne_zero, and_false, ite_true, ite_false,
      zero_add, zero_sub, ← neg_smul, pow_succ (-1 : K)]
    congr 1
    push_cast
    ring
  · rename_i i
    simp [flux, Nat.factorial_succ, mul_comm]
  · rename_i i j
    have hij : i.succ + j = i + j.succ := by omega
    have hp : i.succ + j.succ = i + j.succ + 1 := by omega
    simp only [flux, Nat.factorial_succ, Nat.succ_sub_one, Nat.succ_ne_zero,
      and_false, ite_false, zero_add, hij, hp, ← sub_smul, pow_succ (-1 : K)]
    congr 1
    push_cast
    have hi : (i.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have hj : (j.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have h1 : (i : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    have h2 : (j : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have h3 : (i : K) + (j + 1) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (i + j.succ)
    field_simp
    ring

private theorem shiftFlux {G : Type*} [AddCommGroup G] (f : ℕ → G) (t : ℕ)
    (h : f t = 0) :
    (∑ i ∈ range (t + 1), if i = 0 then 0 else f (i - 1)) =
      ∑ i ∈ range (t + 1), f i := by
  rw [sum_range_succ', sum_range_succ f]
  simp [h]

theorem expDen_inverse (A : Matrix ι ι K) (T : ℕ) (ht : 0 < T) (ha : A ^ T = 0) :
    expDen_trunc A T * expDen_trunc (-A) T = 1 := by
  cases T with
  | zero => omega
  | succ t =>
    have hz (i j : ℕ) (h : t ≤ i + j) : flux A i j = 0 := by
      unfold flux
      rw [show i + j + 1 = t + 1 + (i + j - t) by omega, pow_add, ha,
        zero_mul, smul_zero]
    rw [expDen_trunc, expDen_trunc, sum_mul]
    simp only [mul_sum, splitTerm, sum_sub_distrib,
      sum_add_distrib]
    have hx : (∑ i ∈ range (t + 1), ∑ j ∈ range (t + 1),
        if i = 0 then 0 else flux A (i - 1) j) =
        ∑ i ∈ range (t + 1), ∑ j ∈ range (t + 1), flux A i j := by
      rw [sum_comm, sum_comm (f := fun i j => flux A i j)]
      exact sum_congr rfl fun j _ => shiftFlux (fun i => flux A i j) t (hz t j (by omega))
    have hy : (∑ i ∈ range (t + 1), ∑ j ∈ range (t + 1),
        if j = 0 then 0 else flux A i (j - 1)) =
        ∑ i ∈ range (t + 1), ∑ j ∈ range (t + 1), flux A i j :=
      sum_congr rfl fun i _ => shiftFlux (flux A i) t (hz i t (by omega))
    rw [hx, hy, add_sub_cancel_right]
    simp [ite_and]

end Q484.Smooth
