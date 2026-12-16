import Mathlib

namespace Q484.JointCrystal
open scoped nonZeroDivisors

theorem curveBoxPrincipalUnit {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    [Algebra R L] [IsFractionRing R L] (x : L)
    (h : FractionalIdeal.spanSingleton R⁰ x = (1 : FractionalIdeal R⁰ L)) :
    ∃ u : Rˣ, algebraMap R L (u : R) = x := by
  have he : FractionalIdeal.spanSingleton R⁰ (1 : L) = FractionalIdeal.spanSingleton R⁰ x := by
    rw [map_one,h]
  obtain ⟨u,hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp he
  change (u : R) • (1 : L) = x at hu
  rw [Algebra.smul_def,mul_one] at hu
  exact ⟨u,hu⟩

end Q484.JointCrystal
