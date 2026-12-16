import Mathlib

namespace Q484.Curve

theorem endIntegral {R Ω : Type*} [Ring R] [Ring Ω] [Module.Finite ℤ R]
    (φ : R →+* Ω) (x : R) : IsIntegral ℤ (φ x) :=
  IsIntegral.map φ.toIntAlgHom (show IsIntegral ℤ x from Algebra.IsIntegral.isIntegral x)

end Q484.Curve
