import Mathlib

namespace Q484.Signed
open PowerSeries

/- §8, lines 3612–3624. Multiplicativity of characteristic ideals in
the quotient exact sequence gives the association after multiplication
by the common denominator. This works over any domain of coefficients,
so in particular the constant relating leading terms over ℤₚ is a unit. -/
theorem characteristic_transfer {R : Type*} [CommRing R] [IsDomain R]
    {h ξ v c g : PowerSeries R} {r : ℕ} (hh : h ≠ 0)
    (hchar : Associated (c * g) (ξ * h)) (he : v * h = c * g)
    (ho : v.order = r) :
    ξ.order = r ∧ ∃ u : Rˣ, coeff r ξ = coeff r v * ↑u := by
  obtain ⟨u, hu⟩ := hchar
  have hx : ξ = v * ↑u := by
    apply mul_right_cancel₀ hh
    rw [mul_right_comm v, he, hu]
  have hunit : IsUnit (constantCoeff (u : PowerSeries R)) := u.isUnit.map constantCoeff
  have hz : (u : PowerSeries R).order = 0 := by
    by_contra hn
    exact hunit.ne_zero (order_ne_zero_iff_constCoeff_eq_zero.mp hn)
  constructor
  · rw [hx, order_mul, hz, add_zero, ho]
  · refine ⟨hunit.unit, ?_⟩
    have hn : (r, 0) ∈ Finset.HasAntidiagonal.antidiagonal r := by simp
    rw [hx, PowerSeries.coeff_mul, Finset.sum_eq_single_of_mem (r, 0) hn]
    · rw [IsUnit.unit_spec]
      simp only [coeff_zero_eq_constantCoeff]
    · rintro ⟨i, j⟩ hij hne
      have hs : i + j = r := by simpa using hij
      have hi : i < r := by
        by_contra! hn
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      exact mul_eq_zero_of_left ((order_eq_nat.mp ho).2 i hi) _

end Q484.Signed
