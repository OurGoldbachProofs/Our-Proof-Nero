import Q484.Curve.StollDimension
import Q484.Curve.StollScheme

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry TopologicalSpace
attribute [local instance] schemePointZariski pointZariski

theorem stoll_scheme_dimensions {K : Type} [Field K] [IsAlgClosed K]
    (X : Over (Spec (.of K))) [IsProper X.hom] [IrreducibleSpace X.left]
    (Y : AbelianVariety K) (hx : topologicalKrullDim X.left ≤ 1)
    (hy : 1 < topologicalKrullDim Y.variety.left) :
    (∀ S : Set (fieldSource K ⟶ X), IsClosed S → S ≠ Set.univ → S.Finite) ∧
    (∃ S : Set Y.points, IsClosed S ∧ S ≠ Set.univ ∧ S.Infinite) := by
  have hloc := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hcompact := QuasiCompact.compactSpace_of_compactSpace X.hom
  have hnoeth : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  have hj := LocallyOfFiniteType.jacobsonSpace Y.variety.hom
  refine ⟨stoll_closed_curve (pointSupport X) ⟨rfl⟩ (stoll_support_injective X)
    (stoll_support_range X) hx, ?_⟩
  exact stoll_closed_dim (fun y : Y.points => pointSupport Y.variety y.toMul)
    ⟨rfl⟩ (stoll_support_range Y.variety) hy

end Q484.Curve
