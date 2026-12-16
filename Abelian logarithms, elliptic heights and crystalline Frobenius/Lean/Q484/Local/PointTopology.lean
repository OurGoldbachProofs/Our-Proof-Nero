import Q484.Geometry.Chart

open AlgebraicGeometry CategoryTheory Filter Topology Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] fieldPointTopology

noncomputable section

variable {K : Type*} [NontriviallyNormedField K]
    {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]

@[instance_reducible] def pointAnalyticTopology (A : Over (Spec (.of K))) [GrpObj A]
    [IsCommMonObj A] : TopologicalSpace (schemePoints A (fieldSource K)) :=
  TopologicalSpace.induced (fun x : schemePoints A (fieldSource K) =>
    fieldPointArrow K K ≫ x.toMul) (fieldPointTopology K A)

end
end Q484.Local
