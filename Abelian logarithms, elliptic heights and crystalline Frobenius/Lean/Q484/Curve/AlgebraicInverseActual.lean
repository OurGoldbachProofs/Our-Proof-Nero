import Q484.Curve.AlgebraicInverse
import Q484.Curve.DerivationAlgebraic

namespace Q484.Curve
open Filter Topology Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology

theorem algebraic_inverse {k L : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [NontriviallyNormedField L] [CharZero L] [Algebra k L]
    {A : AbelianVariety k} (E : VectorExtension A) {d : ℕ}
    (C : E.parameters (Fin d)) (good : E.goodParameters C) :
    ∀ᶠ x in 𝓝 (0 : E.ambientPoints L),
      (∀ j, E.ambientCoord C x j ∈ Set.range (algebraMap k L)) →
        ∃ y : E.points, restrictPoints E.total (fieldPointArrow k L) y = x :=
  algebraic_inverse_of_derivations E C good derivation_algebraic

end Q484.Curve

