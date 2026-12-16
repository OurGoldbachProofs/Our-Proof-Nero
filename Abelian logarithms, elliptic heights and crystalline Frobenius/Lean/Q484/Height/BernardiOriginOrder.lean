import Q484.Height.BernardiOrigin

namespace Q484.Height

/-- At primes where both points reduce to the origin the unit in the
formal secant factorization contributes zero. The two distances equal
the orders of the sum and difference in the formal parameter. -/
theorem bernardi_origin_order (p : ℕ) [Fact p.Prime]
    {R : Type*} [CommRing R] (j : R →+* ℚ)
    (t u r X Y U : R) (x y : ℚ)
    (hx : j X = j t ^ 2 * x) (hy : j Y = j u ^ 2 * y)
    (h : u^2*X - t^2*Y = (t-u)*(t-r)*U)
    (ht : j t ≠ 0) (hu : j u ≠ 0) (hne : x ≠ y)
    (unit : padicValRat p (j U) = 0) :
    padicValRat p (x-y) =
      padicValRat p (j t-j r) + padicValRat p (j t-j u) -
        (2 * padicValRat p (j t) + 2 * padicValRat p (j u)) := by
  have eq := BernardiOrigin.x_denominator j t u r X Y U x y hx hy h
  have left := mul_ne_zero (pow_ne_zero 2 ht) (pow_ne_zero 2 hu)
  have right := mul_ne_zero left (sub_ne_zero.mpr hne)
  rw [eq] at right
  obtain ⟨hab,hU⟩ := mul_ne_zero_iff.mp right
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  have he := congrArg (padicValRat p) eq
  rw [padicValRat.mul left (sub_ne_zero.mpr hne),
    padicValRat.mul (pow_ne_zero 2 ht) (pow_ne_zero 2 hu),
    padicValRat.pow,padicValRat.pow,padicValRat.mul hab hU,padicValRat.mul ha hb,unit] at he
  norm_num at he
  omega

end Q484.Height
