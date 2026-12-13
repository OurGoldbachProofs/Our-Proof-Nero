import LebBase
import LebRecipFirstAnalytic
open Complex
open scoped Real
namespace Leb

theorem poisson_mode_nat {h : ℝ} (hh : 0 < h) (n : ℕ) (t : ℝ) :
    (∫ x : ℝ in (-π)..π, exp ((n : ℂ) * x * I) * (poisson (Real.exp (-h)) (x-t) : ℂ)) =
    2 * (π : ℂ) * exp (-(n : ℂ)*h) * exp ((n : ℂ)*t*I) := by
  have ev := poisson_eval (Real.exp_pos (-h)) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh))
    t ((Polynomial.X : Polynomial ℂ) ^ n)
  simp only [Polynomial.eval_X_pow, mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_exp,
    Complex.ofReal_neg, mul_neg, mul_assoc] at ev
  rw [neg_mul, mul_assoc (n : ℂ), mul_assoc (2 * (π : ℂ)), mul_assoc (2 : ℂ), ← ev]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [mul_comm, poisson, show x-t = -(t-x) by ring, Real.cos_neg, mul_assoc (n : ℂ), mul_assoc (2 : ℝ)]

theorem poisson_mode {h : ℝ} (hh : 0 < h) (k : ℤ) (t : ℝ) :
    (∫ x : ℝ in (-π)..π, exp (-(k : ℂ) * x * I) * (poisson (Real.exp (-h)) (x-t) : ℂ)) =
    2 * (π : ℂ) * exp (-(k.natAbs : ℂ)*h) * exp (-(k : ℂ)*t*I) := by
  obtain ⟨n,rfl|rfl⟩ := k.eq_nat_or_neg
  · have flip := intervalIntegral.integral_comp_neg (a := -π) (b := π)
      (fun x : ℝ => exp (-(n : ℂ)*x*I) * (poisson (Real.exp (-h)) (x-t) : ℂ))
    simp only [neg_neg, ofReal_neg, neg_mul_neg] at flip
    simp only [Int.cast_natCast, Int.natAbs_natCast]
    rw [← flip]
    have eq (x : ℝ) : poisson (Real.exp (-h)) (-x-t) = poisson (Real.exp (-h)) (x- -t) := by
      rw [poisson, poisson, show -x-t = -(x- -t) by ring, Real.cos_neg]
    simp_rw [eq]
    simpa only [ofReal_neg, mul_neg, neg_mul] using poisson_mode_nat hh n (-t)
  · simpa only [Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast, neg_neg]
      using poisson_mode_nat hh n t

#print axioms poisson_mode
end Leb
