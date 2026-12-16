import Q484.Curve.StollSchemeDimension

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry TopologicalSpace

theorem stollInfinitePoints {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
    (dim : 0 < topologicalKrullDim C.left) : Infinite (fieldSource k ⟶ C) := by
  classical
  have hj := LocallyOfFiniteType.jacobsonSpace C.hom
  constructor
  intro h
  have fin : (closedPoints C.left).Finite := by
    rw [← stoll_support_range C]
    exact Set.finite_range _
  have sub : (closedPoints C.left).Subsingleton := by
    apply (fin.isDiscrete_of_subset_closedPoints (Set.Subset.refl _)).subsingleton_of_isPreirreducible
    have hir : IsIrreducible (closedPoints C.left) := by
      rw [← isIrreducible_iff_closure,closure_closedPoints]
      exact IrreducibleSpace.isIrreducible_univ _
    exact hir.2
  obtain ⟨x,_,hx⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty : (Set.univ : Set C.left).Nonempty) isOpen_univ.isLocallyClosed
  have hs := closure_minimal (show closedPoints C.left ⊆ {x} from fun _ hy => sub hy hx)
    (show IsClosed ({x} : Set C.left) from hx)
  rw [closure_closedPoints] at hs
  letI : Subsingleton C.left := ⟨fun y z =>
    (Set.mem_singleton_iff.mp (hs (Set.mem_univ y))).trans
      (Set.mem_singleton_iff.mp (hs (Set.mem_univ z))).symm⟩
  exact dim.not_ge (topologicalKrullDim_zero_of_discreteTopology C.left)

end Q484.Curve
