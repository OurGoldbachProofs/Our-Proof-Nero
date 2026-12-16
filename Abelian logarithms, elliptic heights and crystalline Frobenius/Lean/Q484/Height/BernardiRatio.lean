import Q484.Height.Bernardi

namespace Q484.Height

private theorem bernardi_nat_unit (n : ℕ) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → multiplicity p n = 0) : n = 1 := by
  by_contra ne
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ne
  let : Fact p.Prime := ⟨hp⟩
  exact (dvd_iff_multiplicity_ne_zero hn).mp hd (h p hp)

/-- A nonzero rational with trivial finite valuations is a sign. -/
theorem bernardi_rat_sign (q : ℚ) (hq : q ≠ 0)
    (h : ∀ p : ℕ, p.Prime → padicValRat p q = 0) : q = 1 ∨ q = -1 := by
  have zeroes (p : ℕ) (hp : p.Prime) :
      multiplicity p q.num.natAbs = 0 ∧ multiplicity p q.den = 0 := by
    have e := h p hp
    rw [padicValRat_def, padicValInt] at e
    have z := Rat.num_or_den_zero_padicVal q hp
    rw [padicValInt] at z
    omega
  have hn := bernardi_nat_unit q.num.natAbs
    (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)) (fun p hp => (zeroes p hp).1)
  have hd := bernardi_nat_unit q.den q.den_nz (fun p hp => (zeroes p hp).2)
  have hnum : q.num = 1 ∨ q.num = -1 := by omega
  rw [← Rat.num_div_den q]
  rcases hnum with hnum | hnum <;> simp [hnum, hd]

variable {K : Type*} [Field K] [CharZero K]

/-- Section 6.4, denominator formula. The valuation input is the pullback
of the diagonal, graph of inversion and the two origin axes. -/
theorem bernardi_ratio (a b c d x : ℚ) (s : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → padicValRat p x = padicValRat p a + padicValRat p b -
      (2 * padicValRat p c + 2 * padicValRat p d)) (hs : s = (x : K)) :
    ∃ ε : K, ε ^ 2 = 1 ∧ (a : K) * (b : K) / ((c : K)^2 * (d : K)^2) = ε * s := by
  have hab := mul_ne_zero ha hb
  have hcd := mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hd)
  have hq := div_ne_zero hab hcd
  have sign := bernardi_rat_sign (a*b/(c^2*d^2)/x) (div_ne_zero hq hx) (by
    intro p hp
    let : Fact p.Prime := ⟨hp⟩
    rw [padicValRat.div hq hx, padicValRat.div hab hcd, padicValRat.mul ha hb,
      padicValRat.mul (pow_ne_zero 2 hc) (pow_ne_zero 2 hd), padicValRat.pow,
      padicValRat.pow, hv p hp]
    norm_num)
  refine ⟨((a*b/(c^2*d^2)/x : ℚ) : K), ?_, ?_⟩
  · rcases sign with e | e <;> rw [e] <;> norm_num
  · rw [hs]
    conv_rhs => rw [← Rat.cast_mul, div_mul_cancel₀ _ hx]
    push_cast
    <;> rfl

theorem bernardi_log_sign (L : K → K)
    (mulL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a*b) = L a + L b)
    (ε : K) (he : ε^2 = 1) : L ε = 0 := by
  have ne : ε ≠ 0 := by
    intro e
    simp [e] at he
  have h := mulL 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  have e := mulL ε ε ne ne
  rw [← pow_two, he] at e
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
  linear_combination -e - h

end Q484.Height


