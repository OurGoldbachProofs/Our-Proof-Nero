import Mathlib

namespace Q484.Stopping

open Finset

private theorem stopping_abs_sum {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- L1244. Apply to the square submatrix on the selected rows. -/
theorem stopping_minor_size {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (B : ℕ) (h : ∀ i j, (A i j).natAbs ≤ B) :
    A.det.natAbs ≤ n.factorial * B ^ n := by
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n),
        ((↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, A (σ i) i).natAbs := by
      exact stopping_abs_sum _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := by
      apply sum_le_sum
      intro σ _
      rw [Int.natAbs_mul]
      have hs : (↑(Equiv.Perm.sign σ) : ℤ).natAbs = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
      rw [hs, one_mul]
      suffices ∀ s : Finset (Fin n), (∏ i ∈ s, A (σ i) i).natAbs ≤ B ^ s.card by
        simpa using this univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [prod_insert ha, Int.natAbs_mul, card_insert_of_notMem ha, pow_succ']
        exact Nat.mul_le_mul (h _ _) ih
    _ = _ := by simp [Fintype.card_perm]

/-- Distinct prime divisors consume at least one binary digit apiece. -/
theorem stopping_prime_product (z : ℤ) (hz : z ≠ 0) (s : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hd : ∀ p ∈ s, p ∣ z.natAbs) :
    2 ^ s.card ≤ z.natAbs := by
  have hn : z.natAbs ≠ 0 := by simpa using hz
  have hs : s ⊆ z.natAbs.primeFactors := by
    intro p h
    exact Nat.mem_primeFactors.mpr ⟨hp p h, hd p h, hn⟩
  calc
    _ = ∏ _p ∈ s, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod (fun p h => (hp p h).two_le)
    _ ≤ z.natAbs := by
      apply Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      have he := Finset.prod_sdiff hs (f := fun p : ℕ => p)
      apply dvd_trans _ (Nat.prod_primeFactors_dvd z.natAbs)
      rw [← he]
      exact dvd_mul_left _ _

/-- L1244. An explicit count given a binary bound for the entries. -/
theorem stopping_bad_prime_count {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hz : A.det ≠ 0) (b c : ℕ) (hc : n.factorial ≤ 2 ^ c)
    (h : ∀ i j, (A i j).natAbs ≤ 2 ^ b) (s : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hd : ∀ p ∈ s, p ∣ A.det.natAbs) :
    s.card ≤ c + b * n := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add, pow_mul]
  exact (stopping_prime_product _ hz s hp hd).trans
    ((stopping_minor_size A _ h).trans (Nat.mul_le_mul_right _ hc))

/-- L1244. Reduction commutes with the determinant, so each prime at
which the selected minor vanishes is counted in the preceding bound. -/
theorem stopping_reduced_minor_count {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hz : A.det ≠ 0) (b c : ℕ) (hc : n.factorial ≤ 2 ^ c)
    (h : ∀ i j, (A i j).natAbs ≤ 2 ^ b) (s : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p)
    (hd : ∀ p ∈ s, ((Int.castRingHom (ZMod p)).mapMatrix A).det = 0) :
    s.card ≤ c + b * n := by
  apply stopping_bad_prime_count A hz b c hc h s hp
  intro p hps
  have hdet := hd p hps
  rw [← RingHom.map_det] at hdet
  have hdiv : (p : ℤ) ∣ A.det := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdet
  simpa using Int.natAbs_dvd_natAbs.mpr hdiv

end Q484.Stopping
