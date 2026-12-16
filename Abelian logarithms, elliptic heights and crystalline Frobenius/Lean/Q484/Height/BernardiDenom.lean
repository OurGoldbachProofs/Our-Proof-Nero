import Q484.Height.BernardiVal

namespace Q484.Height

theorem bernardi_denom (p : ℕ) [Fact p.Prime] (x : ℚ) (d : ℕ)
    (hd : 0 < d) (hden : x.den = d^2) :
    min 0 (bernardiVal p x) = ((-2 * padicValRat p (d : ℚ) : ℤ) : WithTop ℤ) := by
  by_cases hx : x = 0
  · subst x
    have e : d = 1 := by
      norm_num at hden
      nlinarith
    simp [e]
  have h := Rat.num_or_den_zero_padicVal x (Fact.out : p.Prime)
  rw [hden, Nat.multiplicity_pow] at h
  have eq : min 0 (padicValRat p x) = -2 * padicValRat p (d : ℚ) := by
    rw [padicValRat_def, hden, Nat.multiplicity_pow, padicValRat.of_nat]
    omega
  rw [bernardiVal_eq p x hx, ← eq]
  rcases le_total 0 (padicValRat p x) with he | he
  · rw [min_eq_left he, min_eq_left (show (0 : WithTop ℤ) ≤ ↑(padicValRat p x) from
      WithTop.coe_le_coe.mpr he)]
    rfl
  · rw [min_eq_right he, min_eq_right (show (↑(padicValRat p x) : WithTop ℤ) ≤ 0 from
      WithTop.coe_le_coe.mpr he)]

end Q484.Height
