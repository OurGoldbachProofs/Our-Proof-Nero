import Q473Plus.Exact.Words

namespace Q473Plus.Exact.Words

theorem strict_block {w : ℕ → ℕ} {q : ℕ} (bits : ∀ i, w i ≤ 1)
    (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (changes : ∃ i j, w i ≠ w j) :
    0 < block w 0 q ∧ block w 0 q < 2 ^ q - 1 := by
  have hd : 1 < (2 : ℕ)^q := one_lt_pow₀ (by decide) hq.ne'
  have step (i : ℕ) (b : ℕ) (hb : b ≤ 1)
      (he : block w i q = (2 ^ q - 1) * b) :
      w i = b ∧ block w (i+1) q = (2 ^ q - 1) * b := by
    have h := rotate period i
    have hu := block_lt bits (i+1) q
    have hw := bits i
    rw [he] at h
    have hd' : 0 < 2 ^ q - 1 := by omega
    have hu' : block w (i+1) q ≤ 2 ^ q - 1 := by omega
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · simp only [mul_zero] at h ⊢
      have e : w i = 0 := by
        by_contra ne
        have := Nat.mul_pos hd' (Nat.pos_of_ne_zero ne)
        omega
      rw [e,mul_zero] at h
      exact ⟨e,by omega⟩
    · simp only [mul_one] at h ⊢
      have e : w i = 1 := by
        by_contra ne
        rw [show w i = 0 by omega, mul_zero] at h
        omega
      rw [e,mul_one] at h
      exact ⟨e,by omega⟩
  have ne (b : ℕ) (hb : b ≤ 1) : block w 0 q ≠ (2 ^ q - 1) * b := by
    intro e
    have all (i : ℕ) : block w i q = (2 ^ q - 1) * b := by
      induction i with
      | zero => exact e
      | succ i ih => exact (step i b hb ih).2
    obtain ⟨i,j,hij⟩ := changes
    exact hij ((step i b hb (all i)).1.trans (step j b hb (all j)).1.symm)
  have h0 := ne 0 (by decide)
  have h1 := ne 1 le_rfl
  have h := block_lt bits 0 q
  simp only [mul_zero,mul_one] at h0 h1
  omega

theorem reduced_bounds {w : ℕ → ℕ} {q u n : ℕ} (bits : ∀ i, w i ≤ 1)
    (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (changes : ∃ i j, w i ≠ w j) (hn : 0 < n)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) :
    0 < u ∧ u < n := by
  obtain ⟨h0,h1⟩ := strict_block bits period hq changes
  constructor
  · by_contra! h
    rw [show u = 0 by omega, mul_zero] at frac
    exact (Nat.mul_pos h0 hn).ne' frac
  · by_contra! h
    have lt := Nat.mul_lt_mul_of_pos_right h1 hn
    rw [frac] at lt
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left _ h)) lt

theorem reduced_word {w : ℕ → ℕ} {q : ℕ} (bits : ∀ i, w i ≤ 1)
    (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (changes : ∃ i j, w i ≠ w j) :
    ∃ u n : ℕ, Nat.Coprime u n ∧ 0 < u ∧ u < n ∧
      block w 0 q * n = (2 ^ q - 1) * u := by
  obtain ⟨h0,h1⟩ := strict_block bits period hq changes
  let d := Nat.gcd (block w 0 q) (2 ^ q - 1)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ h0
  have hd1 : d ∣ block w 0 q := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ 2 ^ q - 1 := Nat.gcd_dvd_right _ _
  have hn : 0 < (2 ^ q - 1) / d :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hd2) hd
  have frac : block w 0 q * ((2 ^ q - 1) / d) = (2 ^ q - 1) * (block w 0 q / d) := by
    apply mul_right_cancel₀ hd.ne'
    rw [mul_assoc, Nat.div_mul_cancel hd2, mul_assoc, Nat.div_mul_cancel hd1, mul_comm]
  have range := reduced_bounds bits period hq changes hn frac
  exact ⟨_,_,Nat.coprime_div_gcd_div_gcd hd,range.1,range.2,frac⟩

end Q473Plus.Exact.Words
