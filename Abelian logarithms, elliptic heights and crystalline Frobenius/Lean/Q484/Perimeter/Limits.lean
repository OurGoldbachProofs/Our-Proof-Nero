import Mathlib

namespace Q484.Perimeter

/-- On the diagonal m = q = 2^k all overheads are bounded by a constant
times m. Thus a positive gap would force k to be bounded. -/
private theorem diagonalBudget {gap a b d : ℝ}
    (h : ∀ k : ℕ, 1 ≤ k →
      (2 : ℝ)^k * k * gap ≤ (2 : ℝ)^k * a + (k : ℝ) * b + d) :
    gap ≤ 0 := by
  by_contra! hg
  obtain ⟨n, hn⟩ := exists_nat_gt ((a + |b| + |d|) / gap)
  let k := n + 1
  have hk : 1 ≤ k := Nat.succ_pos n
  have hlarge : a + |b| + |d| < (k : ℝ) * gap := by
    apply (div_lt_iff₀ hg).mp
    exact hn.trans (by exact_mod_cast Nat.lt_succ_self n)
  have hkm : (k : ℝ) ≤ (2 : ℝ)^k := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hm : 1 ≤ (2 : ℝ)^k := le_trans (by exact_mod_cast hk) hkm
  have hb : (k : ℝ) * b ≤ (2 : ℝ)^k * |b| :=
    (mul_le_mul_of_nonneg_left (le_abs_self b) (Nat.cast_nonneg k)).trans
      (mul_le_mul_of_nonneg_right hkm (abs_nonneg b))
  have hd : d ≤ (2 : ℝ)^k * |d| := by
    exact (le_abs_self d).trans (by
      simpa using mul_le_mul_of_nonneg_right hm (abs_nonneg d))
  have hstrict := mul_lt_mul_of_pos_left hlarge (by positivity : 0 < (2 : ℝ)^k)
  linarith only [hstrict, hb, hd, h k hk]

/-- Two-reader comparison, paper lines 5279–5286. The budget is
expressed in natural logarithms on both sides. -/
theorem twoReaderLimit {old new tri dist C : ℝ} (hC : 0 < C)
    (h : ∀ m q : ℕ, 2 ≤ m → 2 ≤ q →
      (m : ℝ) * Real.log q * (new + dist) ≤ (m : ℝ) * Real.log q * old +
      ((m : ℝ) * Real.log (C * q) + Real.log (C * m * (q : ℝ)^2)) * tri) :
    new - old ≤ tri - dist := by
  have hgap : Real.log 2 * (new + dist - old - tri) ≤ 0 := by
    apply diagonalBudget (a := Real.log C * tri) (b := 3 * Real.log 2 * tri)
      (d := Real.log C * tri)
    intro k hk
    have htwo : 2 ≤ (2 : ℕ)^k := by
      exact le_trans (Nat.succ_le_succ hk) (Nat.lt_two_pow_self (n := k))
    have hdiag := h (2^k) (2^k) htwo htwo
    push_cast at hdiag
    have hp : (2 : ℝ)^k ≠ 0 := by positivity
    rw [Real.log_mul hC.ne' hp,
      Real.log_mul (mul_ne_zero hC.ne' hp) (pow_ne_zero 2 hp),
      Real.log_mul hC.ne' hp] at hdiag
    simp only [Real.log_pow, Nat.cast_ofNat] at hdiag
    linarith only [hdiag]
  by_contra! hbad
  exact (not_lt_of_ge hgap) (mul_pos (Real.log_pos (by norm_num)) (by linarith))

end Q484.Perimeter
