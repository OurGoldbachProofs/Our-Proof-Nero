import Q484.Smooth.ChainError

namespace Q484.Smooth

/-- Per-entry budget for the rounded word, including the terminal factor. -/
theorem roundedChain_budget {d n U M P : ℕ} {B δ : ℝ}
    (hd : d ≤ 2 ^ U) (hn : n ≤ U) (hb : 0 ≤ B) (hB : B ≤ 2 ^ M)
    (hδ : δ ≤ 1 / 2 ^ P) :
    (d : ℝ)^n * ((n+1 : ℕ) : ℝ) * B^n * δ ≤
      (2 : ℝ)^(U*U + U + M*U) / 2^P := by
  have hpow {x : ℝ} {k : ℕ} (hx : 0 ≤ x) (h : x ≤ 2 ^ k) :
      x^n ≤ (2 : ℝ)^(k*U) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ hx h n).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hn)
  have h1 := hpow (show 0 ≤ (d : ℝ) by positivity)
    (show (d : ℝ) ≤ 2^U by exact_mod_cast hd)
  have h2 : ((n + 1 : ℕ) : ℝ) ≤ 2^U := by
    have h : n + 1 ≤ 2^U := (Nat.succ_le_succ hn).trans (Nat.lt_two_pow_self (n := U))
    exact_mod_cast h
  have h3 := hpow hb hB
  refine (mul_le_mul_of_nonneg_left hδ (by positivity :
    0 ≤ (d : ℝ)^n * ((n+1 : ℕ) : ℝ) * B^n)).trans ?_
  rw [← mul_div_assoc, mul_one, pow_add, pow_add]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
      (by positivity) (by positivity)) (by positivity)

/-- Absolute entrywise sum, hence also a bound for the Frobenius error.
The denominator retains the full precision even when the cost exceeds P. -/
theorem roundedChain_global {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (L R : List (Matrix I I ℂ)) (D E : Matrix I J ℂ)
    {U M P : ℕ} {B δ : ℝ}
    (h : List.Forall₂ (fun X Y => ∀ i j, entryApprox B δ (X i j) (Y i j)) L R)
    (he : ∀ i j, entryApprox B δ (D i j) (E i j))
    (hd : Fintype.card I ≤ 2^U) (hn : L.length ≤ U)
    (hb : 0 ≤ B) (hB : B ≤ 2^M) (hδ : δ ≤ 1 / 2^P)
    (hc : Fintype.card (I × J) ≤ 2^U) :
    (∑ p : I × J, ‖(L.prod * D) p.1 p.2 - (R.prod * E) p.1 p.2‖) ≤
      (2 : ℝ)^(U + (U*U + U + M*U)) / 2^P := by
  calc
    _ ≤ ∑ _p : I × J, (2 : ℝ)^(U*U + U + M*U) / 2^P := by
      refine Finset.sum_le_sum fun p _ => ?_
      exact (roundedChain L R D E B δ h he p.1 p.2).2.2.trans
        (roundedChain_budget hd hn hb hB hδ)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc,
        pow_add (2 : ℝ) U (U*U + U + M*U)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)) (by positivity)

end Q484.Smooth
