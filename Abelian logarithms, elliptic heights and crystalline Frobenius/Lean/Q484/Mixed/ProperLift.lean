import Q484.Mixed.SchemeTorus
import Q484.Geometry.Abelian

open CategoryTheory AlgebraicGeometry

namespace Q484.Mixed
open Q484.Geometry

set_option backward.isDefEq.respectTransparency false in
/-- A point over the fraction field extends uniquely over the valuation ring. -/
theorem properLift {K : Type} [Field K] (A : AbelianVariety K) (R F : Type)
    [CommRing R] [IsDomain R] [ValuationRing R] [Field F]
    [Algebra K R] [Algebra K F] [Algebra R F] [IsScalarTower K R F] [IsFractionRing R F]
    (x : algebraSpec K F ⟶ A.variety) :
    ∃! y : algebraSpec K R ⟶ A.variety,
      algebraSpecPoint K R F (IsScalarTower.toAlgHom K R F) ≫ y = x := by
  let i := algebraSpecPoint K R F (IsScalarTower.toAlgHom K R F)
  let sq : ValuativeCommSq A.variety.hom :=
    { R := R
      K := F
      i₁ := x.left
      i₂ := (algebraSpec K R).hom
      commSq := ⟨(Over.w x).trans (Over.w i).symm⟩ }
  have h : ValuativeCriterion A.variety.hom := by
    have hp : IsProper A.variety.hom := inferInstance
    rw [IsProper.eq_valuativeCriterion] at hp
    exact hp.1.1.1
  obtain ⟨u⟩ := h sq
  refine ⟨Over.homMk u.default.l u.default.fac_right, ?_, ?_⟩
  · apply Over.OverMorphism.ext
    exact u.default.fac_left
  · intro y hy
    let z : sq.commSq.LiftStruct :=
      ⟨y.left, congrArg (fun t : algebraSpec K F ⟶ A.variety => t.left) hy, Over.w y⟩
    apply Over.OverMorphism.ext
    exact congrArg (fun t : sq.commSq.LiftStruct => t.l) (u.uniq z)

end Q484.Mixed
