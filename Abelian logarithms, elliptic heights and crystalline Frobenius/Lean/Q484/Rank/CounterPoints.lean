import Mathlib

namespace Q484.Rank

theorem counter_point_on_curve :
    (75 / 8 : ℚ)^2 = (25 / 4 : ℚ)^3 - 25 * (25 / 4 : ℚ) := by
  norm_num

theorem counter_point_nonintegral :
    (¬ ∃ n : ℤ, (n : ℚ) = 25 / 4) ∧ (¬ ∃ n : ℤ, (n : ℚ) = 75 / 8) := by
  constructor
  · rintro ⟨n, h⟩
    have h' : n * 4 = (25 : ℤ) := by
      exact_mod_cast (eq_div_iff (by norm_num : (4 : ℚ) ≠ 0)).mp h
    omega
  · rintro ⟨n, h⟩
    have h' : n * 8 = (75 : ℤ) := by
      exact_mod_cast (eq_div_iff (by norm_num : (8 : ℚ) ≠ 0)).mp h
    omega

variable {G : Type*} [AddCommGroup G]

/-- The geometric input is the automorphism (x,y) ↦ (-x,iy) on E,
whose square is negation. Infinite order means no nonzero integer kills P. -/
theorem counter_point_independence (P : G) (ι : G →+ G)
    (hsq : ι (ι P) = -P) (hinf : ∀ n : ℤ, n • P = 0 → n = 0)
    (a b : ℤ) (h : a • P + b • ι P = 0) : a = 0 ∧ b = 0 := by
  have hi := congrArg ι h
  rw [map_add, map_zsmul, map_zsmul, hsq, smul_neg, map_zero] at hi
  have hn : a^2 + b^2 = 0 := by
    apply hinf
    calc
      (a^2 + b^2) • P = a • (a • P + b • ι P) - b • (a • ι P + -(b • P)) := by
        simp only [pow_two, add_smul, smul_add, smul_neg, ← mul_smul, mul_comm b a]
        abel
      _ = 0 := by rw [h, hi, smul_zero, smul_zero, sub_zero]
  constructor <;> apply sq_eq_zero_iff.mp <;> linarith [sq_nonneg a, sq_nonneg b]

/-- Nagell–Lutz is used only in its x-coordinate implication for the
specified rational point on the nonsingular integral short Weierstrass curve.
The point realization in G and the action of the geometric automorphism
must be supplied by the elliptic curve application. -/
theorem counter_pair_independence (P : G) (ι : G →+ G)
    (hsq : ι (ι P) = -P)
    (nagellLutz : ∀ n : ℤ, n ≠ 0 → n • P = 0 → ∃ m : ℤ, (m : ℚ) = 25 / 4)
    (a b : ℤ) (h : a • (P, ι P) + b • (ι P, -P) = 0) : a = 0 ∧ b = 0 := by
  refine counter_point_independence P ι hsq ?_ a b (congrArg Prod.fst h)
  intro n hn
  by_contra hne
  exact counter_point_nonintegral.1 (nagellLutz n hne hn)

end Q484.Rank
