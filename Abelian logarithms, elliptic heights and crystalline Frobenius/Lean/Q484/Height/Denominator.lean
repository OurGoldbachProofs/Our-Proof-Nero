import Mathlib

namespace Q484.Height

/-- The normalized finite valuation, expressed on the reduced fraction. -/
def denominatorOrder (p : ℕ) (x : ℚ) : ℤ :=
  (x.num.natAbs.factorization p : ℤ) - (x.den.factorization p : ℤ)

private theorem denominator_abs (x : ℚ) :
    |x| = (x.num.natAbs : ℚ) / x.den := by
  calc
    |x| = |(x.num : ℚ) / x.den| := congrArg abs (Rat.num_div_den x).symm
    _ = _ := by
      have hd : |(x.den : ℚ)| = x.den := abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_div, hd]
      congr 1
      have hn : |x.num| = (x.num.natAbs : ℤ) := by simp
      simpa only [Int.cast_natCast, Int.cast_abs] using
        congrArg (fun z : ℤ => (z : ℚ)) hn

/-- Lines 2321–2335. The two rational numbers are nonzero, and the
divisor calculation on the smooth model supplies the primewise equalities. -/
theorem denominator_abs_eq {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ p : ℕ, p.Prime → denominatorOrder p x = denominatorOrder p y) :
    |x| = |y| := by
  have nx : x.num.natAbs ≠ 0 := by simpa using hx
  have ny : y.num.natAbs ≠ 0 := by simpa using hy
  have a := mul_ne_zero nx y.den_nz
  have b := mul_ne_zero ny x.den_nz
  have hf : (x.num.natAbs * y.den).factorization =
      (y.num.natAbs * x.den).factorization := by
    ext p
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul nx y.den_nz, Nat.factorization_mul ny x.den_nz,
        Finsupp.add_apply, Finsupp.add_apply]
      have he := h p hp
      unfold denominatorOrder at he
      omega
    · simp [Nat.factorization, hp]
  have eq : x.num.natAbs * y.den = y.num.natAbs * x.den := by
    have ha := Nat.prod_factorization_pow_eq_self a
    rw [hf] at ha
    exact ha.symm.trans (Nat.prod_factorization_pow_eq_self b)
  rw [denominator_abs x, denominator_abs y]
  apply (div_eq_div_iff (by exact_mod_cast x.den_nz : (x.den : ℚ) ≠ 0)
    (by exact_mod_cast y.den_nz : (y.den : ℚ) ≠ 0)).mpr
  exact_mod_cast eq

theorem denominator_eq_or_neg {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ p : ℕ, p.Prime → denominatorOrder p x = denominatorOrder p y) :
    x = y ∨ x = -y :=
  abs_eq_abs.mp (denominator_abs_eq hx hy h)

theorem denominator_formula (x y : ℚ) (a b c d : ℕ)
    (hx : x ≠ y) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : ∀ p : ℕ, p.Prime → denominatorOrder p (x - y) =
      denominatorOrder p (((a : ℚ) * b) / (c ^ 2 * (d : ℚ) ^ 2))) :
    |x - y| = ((a : ℚ) * b) / (c ^ 2 * (d : ℚ) ^ 2) := by
  have hp : 0 < ((a : ℚ) * b) / (c ^ 2 * (d : ℚ) ^ 2) := by positivity
  exact (denominator_abs_eq (sub_ne_zero.mpr hx) hp.ne' h).trans (abs_of_pos hp)

end Q484.Height
