import Mathlib

namespace Q484.Smooth

/- Line 515. Least significant digit first, with leading zeroes retained. -/
theorem unsignedDigits {m : ℕ} (hm : 0 < m) (k u : ℕ) (hu : u < m^k) :
    ∃ d : Fin k → ℕ, (∀ i, d i < m) ∧ u = ∑ i, d i * m^i.val := by
  induction k generalizing u with
  | zero =>
    rw [pow_zero] at hu
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    simp [show u = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at hu
    obtain ⟨d, hd, he⟩ := ih (u / m) ((Nat.div_lt_iff_lt_mul hm).mpr hu)
    refine ⟨Fin.cons (u % m) d, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using Nat.mod_lt u hm
      | succ i => simpa using hd i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, pow_succ, ← mul_assoc, ← Finset.sum_mul, ← he]
      exact (Nat.mod_add_div u m).symm.trans (by rw [mul_comm m])

theorem signedDigits {m k : ℕ} (hm : 0 < m) (u : ℤ) (hu : u.natAbs < m^k) :
    ∃ d : Fin k → ℤ, (∀ i, (d i).natAbs < m) ∧
      u = ∑ i, d i * (m : ℤ)^i.val := by
  obtain ⟨d, hd, he⟩ := unsignedDigits hm k u.natAbs hu
  have hc : |u| = ∑ i, (d i : ℤ) * (m : ℤ)^i.val := by
    rw [← Int.natCast_natAbs, he]
    push_cast
    rfl
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h] at hc
    exact ⟨fun i => d i, fun i => by simpa using hd i, hc⟩
  · rw [abs_of_nonpos h] at hc
    refine ⟨fun i => -(d i : ℤ), fun i => by simpa using hd i, ?_⟩
    simp only [neg_mul, Finset.sum_neg_distrib, ← hc, neg_neg]

/-- Put m in slots before j, the digit in slot j, and one afterwards. -/
def digitFactor {k : ℕ} (m : ℕ) (d : ℤ) (j i : Fin k) : ℤ :=
  if i.val < j.val then m else if i.val = j.val then d else 1

theorem digitFactor_prod {k : ℕ} (m : ℕ) (d : ℤ) (j : Fin k) :
    (∏ i, digitFactor m d j i) = d * (m : ℤ)^j.val := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    cases j using Fin.cases with
    | zero => simp [digitFactor]
    | succ j =>
      have ht : (fun i : Fin k => digitFactor m d j.succ i.succ) =
          digitFactor m d j := by
        funext i
        simp [digitFactor]
      rw [ht, ih]
      simp only [digitFactor, Fin.val_zero, Fin.val_succ, Nat.succ_pos, ite_true, pow_succ]
      ring

theorem digitWord {m k : ℕ} (hm : 0 < m) (u : ℤ) (hu : u.natAbs < m^k) :
    ∃ d : Fin k → ℤ, (∀ j, (d j).natAbs < m) ∧
      (∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) ∧
      u = ∑ j, ∏ i, digitFactor m (d j) j i := by
  obtain ⟨d, hd, he⟩ := signedDigits hm u hu
  refine ⟨d, hd, ?_, by simpa only [digitFactor_prod] using he⟩
  intro j i
  unfold digitFactor
  split
  · simp
  split
  · exact (hd j).le
  · simpa using (show 1 ≤ m by omega)

end Q484.Smooth


