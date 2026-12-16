import Mathlib

namespace Q484.Signed

variable {K : Type*} [NormedField K]

/-- The norm comparison in §8, lines 3839–3850. -/
theorem sigma_denominator_norm {D R d S s e l z : K} {n : ℕ}
    (hD : D ^ 2 = R * d ^ (2 * n)) (hS : S ^ 2 = R * s ^ (2 * n) * e)
    (he : ‖e‖ = 1) (hs : ‖s‖ = ‖d‖) (hz : ‖S‖ = ‖l * z‖) :
    ‖D‖ = ‖l * z‖ := by
  have h : ‖D‖ ^ 2 = ‖S‖ ^ 2 := by
    rw [← norm_pow, ← norm_pow, hD, hS]
    simp only [norm_mul, norm_pow, he, hs, mul_one]
  rw [← hz]
  nlinarith [norm_nonneg D, norm_nonneg S]

theorem sigma_disc_norm [IsUltrametricDist K] {x y : K}
    (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have hu := IsUltrametricDist.norm_add_le_max (x - y) y
  have hv := IsUltrametricDist.norm_add_le_max (y - x) x
  rw [sub_add_cancel, max_eq_right h.le] at hu
  rw [sub_add_cancel, norm_sub_rev] at hv
  exact le_antisymm hu ((le_max_iff.mp hv).resolve_left (not_le.mpr h))

/-- The square root may be chosen in the algebraic field F, while
the analytic sigma values live in the normed extension K. -/
theorem sigma_algebraic_denominator {F : Type*} [Field F] [IsAlgClosed F]
    [IsUltrametricDist K] (ι : F →+* K) (R d : F) {S s e l z : K} {n : ℕ}
    (hS : S ^ 2 = ι R * s ^ (2 * n) * e)
    (he : ‖e - 1‖ < 1) (hs : ‖s‖ = ‖ι d‖) (hz : ‖S - l * z‖ < ‖l * z‖) :
    ∃ r : F, r ^ 2 = R ∧ ‖ι (r * d ^ n)‖ = ‖l * z‖ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq R (by decide : 0 < (2 : ℕ))
  have he' : ‖e‖ = 1 := by
    simpa using sigma_disc_norm (x := e) (y := 1) (by simpa using he)
  refine ⟨r, hr, sigma_denominator_norm ?_ hS he' hs (sigma_disc_norm hz)⟩
  rw [← map_pow, mul_pow, hr, ← pow_mul, Nat.mul_comm n 2, map_mul, map_pow]

end Q484.Signed

