import Q484.Rank.ClosedSubgroup
import Q484.Rank.ComponentConnected
import Q484.Rank.ReducedSmooth
import Q484.Rank.ComponentVariety

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski

theorem abelian_subgroup {K : Type} [Field K] [IsAlgClosed K] (A : AbelianVariety K)
    (H : AddSubgroup A.points) (hH : IsClosed (H : Set A.points))
    (hc : IsConnected (H : Set A.points)) :
    ∃ (B : AbelianVariety K) (i : B.variety ⟶ A.variety) (_ : IsMonHom i),
      IsClosedImmersion i.left ∧ (B.trivialExtension.pointMap A.trivialExtension i).range = H := by
  obtain ⟨X,g,c,i,hi,hclosed,hr,hp,h⟩ := closed_subgroup A H hH
  let B : AbelianVariety K := {
    variety := X
    group := g
    comm := c
    smooth := reduced_group_smooth X
    proper := hp
    connected := component_geometrically_connected A i H hc h }
  refine ⟨B,i,hi,hclosed,?_⟩
  ext x
  rw [h]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.toMul,rfl⟩
  · rintro ⟨y,hy⟩
    exact ⟨Additive.ofMul y,congrArg Additive.ofMul hy⟩

theorem cyclic_component {K : Type} [Field K] [IsAlgClosed K] (A : AbelianVariety K)
    (x : A.points) :
    ∃ (B : AbelianVariety K) (i : B.variety ⟶ A.variety) (_ : IsMonHom i),
      IsClosedImmersion i.left ∧ (B.trivialExtension.pointMap A.trivialExtension i).range =
      componentIn (pointClosure (AddSubgroup.zmultiples x)
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety))
        (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety) := by
  obtain ⟨hcl,hc⟩ := closed_connected_component (AddSubgroup.zmultiples x)
    (pointTranslation_continuous A.variety) (pointNegation_continuous A.variety)
  exact abelian_subgroup A _ hcl hc

end Q484.Rank
