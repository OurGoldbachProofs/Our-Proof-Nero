import Mathlib
namespace Q484.Curve
open scoped TensorProduct

theorem tensor_noetherian (F T : Type) [Field F] [CommRing T] [Algebra F T]
    [Algebra.FiniteType F T] : IsNoetherianRing (T ⊗[F] T) := by
  letI : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing F T
  exact Algebra.FiniteType.isNoetherianRing T (T ⊗[F] T)

end Q484.Curve
