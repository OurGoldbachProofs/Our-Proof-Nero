import Mathlib

namespace Q484.Signed

/-- The order at zero of the characteristic polynomial counts the dimension
of the nilpotent summand in a Fitting decomposition. -/
theorem fitting_charpoly_order {K U V D : Type*} [Field K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (T : Module.End K U) (R : Module.End K V) (E : Module.End K D)
    (e : D ≃ₗ[K] U × V) (hT : IsNilpotent T) (hR : Function.Bijective R)
    (he : ∀ x, e (E x) = (T (e x).1, R (e x).2)) :
    (E.charpoly : PowerSeries K).order = Module.finrank K U := by
  have hc : e.conj E = T.prodMap R := by
    apply LinearMap.ext
    intro y
    change e (E (e.symm y)) = (T y.1, R y.2)
    rw [he, e.apply_symm_apply]
  have hn : Polynomial.constantCoeff R.charpoly ≠ 0 := by
    intro hz
    obtain ⟨x, hx, hx0⟩ := (LinearMap.charpoly_constantCoeff_eq_zero_iff R).mp hz
    exact hx (hR.1 (hx0.trans (map_zero R).symm))
  have hu : IsUnit (R.charpoly : PowerSeries K) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simpa using hn
  rw [← e.charpoly_conj E, hc, LinearMap.charpoly_prodMap, hT.charpoly_eq_X_pow_finrank]
  simp [PowerSeries.order_mul, PowerSeries.order_zero_of_isUnit hu]

end Q484.Signed
