import Q484.Curve.StollStalkExpansion
import Q484.Curve.StollStalkParameter
import Q484.Curve.StollChart

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
attribute [local instance] Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem stollLocalExpansion {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsIntegral C.left] [LocallyOfFiniteType C.hom]
    (x : fieldSource k ⟶ C) [IsDiscreteValuationRing (stollStalk C x)]
    (π : stollStalk C x) (irr : Irreducible π) :
    ∃ expand : stollStalk C x →ₐ[k] PowerSeries k, expand π = PowerSeries.X := by
  obtain ⟨D,hD⟩ := stollStalkParameter C x π irr
  have hπ : stollResidue C x π = 0 := by
    have sur : Function.Surjective (stollResidue C x).toRingHom := fun a =>
      ⟨algebraMap k (stollStalk C x) a,(stollResidue C x).commutes a⟩
    letI := IsLocalHom.of_surjective (stollResidue C x).toRingHom sur
    by_contra h
    exact irr.not_isUnit (isUnit_of_map_unit (stollResidue C x).toRingHom π (isUnit_iff_ne_zero.mpr h))
  exact ⟨stollStalkExpansion (stollResidue C x) D,
    stollStalkExpansion_param (stollResidue C x) D π hπ hD⟩

end Q484.Curve
