import Mathlib

namespace Q484.Local
open CategoryTheory AlgebraicGeometry Topology
open scoped ENat

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem inducingDimension {f : X → Y} (hf : IsInducing f) :
    topologicalKrullDim X ≤ topologicalKrullDim Y :=
  hf.topologicalKrullDim_le

theorem homeomorphDimension (e : X ≃ₜ Y) :
    topologicalKrullDim X = topologicalKrullDim Y :=
  le_antisymm (inducingDimension e.isInducing) (inducingDimension e.symm.isInducing)

theorem embeddingRangeDimension {f : X → Y} (hf : IsEmbedding f) :
    topologicalKrullDim X = topologicalKrullDim (Set.range f) :=
  homeomorphDimension hf.toHomeomorph

theorem closedImmersionDimension {A B : Scheme} (j : A ⟶ B) [IsClosedImmersion j]
    {d : WithBot ℕ∞} (h : topologicalKrullDim (Set.range j) ≤ d) :
    topologicalKrullDim A ≤ d :=
  (embeddingRangeDimension j.isClosedEmbedding.toIsEmbedding).le.trans h

end Q484.Local
