import Q484.Height.BernardiRatio

namespace Q484.Signed
open Q484.Height

local instance sigmaDenPrime (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

private theorem sigma_val_nonneg (A B : ℚ) (ha : A ≠ 0) (hb : B ≠ 0)
    (q : Nat.Primes) (h : ‖(A : ℚ_[q.val])‖ = ‖(B : ℚ_[q.val])‖) :
    0 ≤ padicValRat q.val A - padicValRat q.val B := by
  rw [← padicValRat.div ha hb, ← Padic.valuation_ratCast (p := q.val),
    ← Padic.norm_le_one_iff_val_nonneg, Rat.cast_div, norm_div, h]
  exact le_of_eq (div_self (norm_ne_zero_iff.mpr (by exact_mod_cast hb)))

theorem sigma_abs_of_local_norm (A B : ℚ) (ha : A ≠ 0)
    (h : ∀ q : Nat.Primes, ‖(A : ℚ_[q.val])‖ = ‖(B : ℚ_[q.val])‖) : |A| = |B| := by
  have hb : B ≠ 0 := by
    intro e
    let q : Nat.Primes := ⟨2,Nat.prime_two⟩
    have he := h q
    rw [e,Rat.cast_zero,norm_zero,norm_eq_zero] at he
    exact ha (by exact_mod_cast he)
  have sign := bernardi_rat_sign (A/B) (div_ne_zero ha hb) (by
    intro p hp
    let q : Nat.Primes := ⟨p,hp⟩
    have h₁ := sigma_val_nonneg A B ha hb q (h q)
    have h₂ := sigma_val_nonneg B A hb ha q (h q).symm
    letI : Fact q.val.Prime := ⟨q.property⟩
    change padicValRat q.val (A/B) = 0
    rw [padicValRat.div ha hb]
    omega)
  rcases sign with e | e
  · rw [(div_eq_iff hb).mp e, one_mul]
  · rw [(div_eq_iff hb).mp e,neg_one_mul,abs_neg]

theorem sigma_den_global (d D n : ℕ) (R : ℚ) (hd : d ≠ 0) (hD : D ≠ 0)
    (h : ∀ q : Nat.Primes, ‖(D : ℚ_[q.val])‖^2 =
      ‖(R : ℚ_[q.val])‖ * ‖(d : ℚ_[q.val])‖^(2*n)) :
    (D : ℚ)^2 = |R| * (d : ℚ)^(2*n) := by
  have e := sigma_abs_of_local_norm ((D : ℚ)^2) (R * (d : ℚ)^(2*n))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hD)) (by
      intro q
      simpa only [Rat.cast_pow,Rat.cast_natCast,Rat.cast_mul,norm_pow,norm_mul] using h q)
  rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_nonneg
    (show 0 ≤ (d : ℚ)^(2*n) by positivity)] at e
  exact e

/-- A vertical factor in the local identity cancels between two sections. -/
theorem sigma_den_proportional (A B C D : ℚ) (ha : A ≠ 0) (hd : D ≠ 0)
    (h : ∀ q : Nat.Primes, ∃ c : ℝ,
      ‖(A : ℚ_[q.val])‖ = c * ‖(B : ℚ_[q.val])‖ ∧
      ‖(C : ℚ_[q.val])‖ = c * ‖(D : ℚ_[q.val])‖) :
    |A| * |D| = |C| * |B| := by
  rw [← abs_mul,← abs_mul]
  apply sigma_abs_of_local_norm _ _ (mul_ne_zero ha hd)
  intro q
  obtain ⟨c,ha',hc'⟩ := h q
  rw [Rat.cast_mul,Rat.cast_mul,norm_mul,norm_mul,ha',hc',mul_right_comm]

end Q484.Signed



