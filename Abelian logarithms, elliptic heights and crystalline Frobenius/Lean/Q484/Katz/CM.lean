import Mathlib

namespace Q484.Katz

private theorem three_mul_sq_ne_one (b : ℚ) : 3 * b ^ 2 ≠ 1 := by
  intro h
  have hs : (3 * b : ℚ) ^ 2 = 3 := by nlinarith
  have hr : ((↑|3 * b| : ℝ)) ^ 2 = 3 := by
    rw [Rat.cast_abs, sq_abs]
    exact_mod_cast hs
  have hi : Irrational (Real.sqrt 3) := by
    simpa using (show Nat.Prime 3 by norm_num).irrational_sqrt
  apply hi
  refine ⟨|3 * b|, ?_⟩
  exact (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ↑|3 * b|)).symm.trans
    (congrArg Real.sqrt hr)

/-- In a rational presentation of ℚ(√−3), no element squares to −1. -/
theorem eisenstein_sq_ne_neg_one {K : Type*} [Field K] [Algebra ℚ K]
    (j : K) (hj : j ^ 2 = -3)
    (span : ∀ x : K, ∃ a b : ℚ, x = algebraMap ℚ K a + algebraMap ℚ K b * j)
    (x : K) : x ^ 2 ≠ -1 := by
  intro hx
  obtain ⟨a, b, rfl⟩ := span x
  have inj := (algebraMap ℚ K).injective
  have zero : ∀ c d : ℚ, algebraMap ℚ K c + algebraMap ℚ K d * j = 0 →
      c = 0 ∧ d = 0 := by
    intro c d h
    have he : algebraMap ℚ K c = -(algebraMap ℚ K d * j) := eq_neg_of_add_eq_zero_left h
    have hr : c ^ 2 = -3 * d ^ 2 := by
      apply inj
      simp only [map_pow, map_mul, map_neg, map_ofNat, he, neg_sq, mul_pow, hj]
      ring
    constructor <;> apply sq_eq_zero_iff.mp <;> nlinarith [sq_nonneg c, sq_nonneg d]
  have h := zero (a ^ 2 - 3 * b ^ 2 + 1) (2 * a * b) (by
    simp only [map_add, map_sub, map_pow, map_mul, map_one, map_ofNat]
    linear_combination hx - (algebraMap ℚ K b) ^ 2 * hj)
  rcases mul_eq_zero.mp h.2 with ha | hb
  · have ha' : a = 0 := by linarith
    exact three_mul_sq_ne_one b (by nlinarith [h.1])
  · nlinarith [h.1, sq_nonneg a]

/-- The Gaussian and Eisenstein quadratic fields are nonisomorphic as rational algebras. -/
theorem gaussian_eisenstein_not_isomorphic
    {F K : Type*} [Field F] [Field K] [Algebra ℚ F] [Algebra ℚ K]
    (i : F) (hi : i ^ 2 = -1) (j : K) (hj : j ^ 2 = -3)
    (span : ∀ x : K, ∃ a b : ℚ, x = algebraMap ℚ K a + algebraMap ℚ K b * j) :
    IsEmpty (F ≃ₐ[ℚ] K) := by
  constructor
  intro e
  apply eisenstein_sq_ne_neg_one j hj span (e i)
  rw [← map_pow, hi, map_neg, map_one]

end Q484.Katz
