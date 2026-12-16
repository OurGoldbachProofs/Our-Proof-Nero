import Q473Plus.Volume.LocalExtension

open scoped Classical

namespace Q473Plus.Volume.Cartier

/-- Pull back the reduced boundary monomial along the primitive
upstairs ray e v. -/
theorem boundary_monomial {ι R : Type*} [Fintype ι] [CommRing R]
    (v : ι → ℕ) (e : ℕ) (t : R) (coord unit : ι → R)
    (hc : ∀ i, coord i = unit i * t ^ (e * v i)) :
    (∏ i, coord i) = (∏ i, unit i) * t ^ (e * ∑ i, v i) := by
  simp_rw [hc]
  rw [Finset.prod_mul_distrib, Finset.mul_sum, Finset.prod_pow_eq_pow_sum]

/-- The local source coefficient consists of the reduced boundary
monomial with exponent mε and the extracted divisor with exponent
m/s when the short finite correction is present. -/
theorem fixed_part_from_coordinates {ι R : Type*} [Fintype ι] [CommRing R]
    (ray : Ray) (v : ι → ℕ) (e m n p : ℕ) (ε : ℚ)
    (hlen : ray.length = (↑(∑ i, v i) : ℚ)) (he : ray.e = e)
    (hn : (n : ℚ) = m * ε)
    (hp : (p : ℚ) = m * (if ε * ray.length < 1 ∧ ray.finiteRay
        then 1 / ray.order else 0))
    (t y b : R) (coord unit : ι → R)
    (hc : ∀ i, coord i = unit i * t ^ (e * v i))
    (hy : p ≠ 0 → t ^ e ∣ y)
    (hb : (∏ i, coord i) ^ n * y ^ p ∣ b) :
    ∃ k : ℕ, (k : ℚ) = m * ray.fixedPart ε ∧ t ^ k ∣ b := by
  classical
  refine ⟨e * (∑ i, v i) * n + e * p, ?_, ?_⟩
  · push_cast
    rw [hn, hp, Ray.fixedPart, he, hlen, Nat.cast_sum]
    split <;> ring
  · apply dvd_trans _ hb
    rw [pow_add, pow_mul, pow_mul t e p]
    apply mul_dvd_mul
    · apply pow_dvd_pow_of_dvd
      rw [boundary_monomial v e t coord unit hc]
      exact dvd_mul_left _ _
    · by_cases h : p = 0
      · simp [h]
      exact pow_dvd_pow_of_dvd (hy h) _

end Q473Plus.Volume.Cartier
