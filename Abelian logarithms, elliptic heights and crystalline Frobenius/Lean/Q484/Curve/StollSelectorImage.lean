import Q484.Curve.SigmaBasisFaithful
import Q484.Curve.SubgroupTangent

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Local Q484.Spread Module
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1600000

theorem stollSelectorImage {F : Type} [Field F] [IsAlgClosed F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra F L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (A : AbelianVariety F) {d : ℕ} (C : A.parameters (Fin d))
    (r : A.variety ⟶ A.variety) [IsMonHom r] :
    ∃ (H : AbelianVariety F) (i : H.variety ⟶ A.variety) (_ : IsMonHom i),
      IsClosedImmersion i.left ∧ subgroupPoints H A i = subgroupPoints A A r ∧ subgroupLie H A i C =
        LinearMap.range ((chartDerivative C).comp (factorDifferential A A r)) := by
  obtain ⟨H,q,i,mq,mi,cl,ft,sur,e⟩ := stoll_image_factor A r
  subst r
  have hr := subgroup_cover L p A A H q q (by
    intro y
    obtain ⟨x,rfl⟩ := quotient_points_surjective A H q y
    exact ⟨x,0,by rw [map_zero,add_zero]⟩)
  rw [sup_idem] at hr
  refine ⟨H,i,mi,cl,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := quotient_points_surjective A H q y
      exact ⟨z,congrArg Additive.ofMul (Category.assoc z.toMul q i).symm⟩
    · rintro ⟨z,rfl⟩
      exact ⟨mapPoints A H q z,congrArg Additive.ofMul (Category.assoc z.toMul q i)⟩
  rw [subgroupLie_eq,factorDifferential_comp A H A q i]
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := LinearMap.range_eq_top.mp hr x
    exact ⟨y,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨factorDifferential H A q x,rfl⟩

end Q484.Curve
