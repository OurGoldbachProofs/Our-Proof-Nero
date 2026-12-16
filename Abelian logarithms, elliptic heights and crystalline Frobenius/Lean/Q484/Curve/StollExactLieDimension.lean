import Q484.Curve.StollLieDimension

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Spread Module
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

theorem stoll_exact_lie_dimension (K : Type) [NontriviallyNormedField K] [CharZero K]
    [CompleteSpace K] [Algebra k K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {n : ℕ} (A H Y : AbelianVariety k)
    (i : H.variety ⟶ A.variety) [IsMonHom i] (π : A.variety ⟶ Y.variety) [IsMonHom π]
    [LocallyOfFiniteType π.left] [Surjective π.left]
    (C : A.parameters (Fin n)) (good : A.goodParameters C)
    (eq : LinearMap.ker (factorDifferential Y A π) = LinearMap.range (factorDifferential A H i)) :
    finrank k (lieSpace Y.variety Y.origin) + finrank k (subgroupLie H A i C) = n := by
  obtain ⟨m,D,hD⟩ := Y.exists_goodParameters
  letI : FiniteDimensional k (lieSpace Y.variety Y.origin) :=
    FiniteDimensional.of_injective (lieParameterEquiv Y D hD).toLinearMap (lieParameterEquiv Y D hD).injective
  letI : FiniteDimensional k (lieSpace A.variety A.origin) :=
    FiniteDimensional.of_injective (lieParameterEquiv A C good).toLinearMap (lieParameterEquiv A C good).injective
  have sur := subgroup_cover K p A A Y π π (by
    intro x
    obtain ⟨y,rfl⟩ := quotient_points_surjective A Y π x
    exact ⟨y,0,by rw [map_zero,add_zero]⟩)
  rw [sup_idem] at sur
  have dim := (factorDifferential Y A π).finrank_range_add_finrank_ker
  rw [sur,finrank_top,← card_eq_lie_finrank A C good,Fintype.card_fin] at dim
  rw [subgroupLie_eq,LinearMap.range_comp,← eq]
  let U := LinearMap.ker (factorDifferential Y A π)
  let F := (chartDerivative C).comp U.subtype
  have inj : Function.Injective F := good.2.1.comp U.subtype_injective
  have e := LinearMap.finrank_range_of_inj inj
  unfold F at e
  rw [LinearMap.range_comp,Submodule.range_subtype] at e
  unfold U at e
  rw [e]
  exact dim

end Q484.Curve
