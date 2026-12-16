import Q484.Curve.StollPrincipal

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry TopologicalSpace
attribute [local instance] pointZariski
noncomputable section
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField

theorem stoll_open_cofinite (hxC : topologicalKrullDim C.left ≤ 1)
    (U : C.left.Opens) [Nonempty U] :
    {x : Pts | pointSupport C x ∉ U}.Finite := by
  have hloc := LocallyOfFiniteType.isLocallyNoetherian C.hom
  have hcompact := QuasiCompact.compactSpace_of_compactSpace C.hom
  have hnoeth : AlgebraicGeometry.IsNoetherian C.left := ⟨⟩
  have hj := LocallyOfFiniteType.jacobsonSpace C.hom
  have hi : Topology.IsInducing (pointSupport C) := ⟨rfl⟩
  have closed := stoll_closed_curve (pointSupport C) hi (stoll_support_injective C)
    (stoll_support_range C) hxC
  have ne : pointSupport C ⁻¹' (U : Set C.left)ᶜ ≠ Set.univ := by
    obtain ⟨z,hz,hcl⟩ := nonempty_inter_closedPoints
      (show (U : Set C.left).Nonempty from ⟨_,(Classical.choice (inferInstance : Nonempty U)).property⟩) U.isOpen.isLocallyClosed
    obtain ⟨x,rfl⟩ := exists_point_of_closed C z hcl
    intro h
    have hm : x ∈ pointSupport C ⁻¹' (U : Set C.left)ᶜ := by rw [h]; trivial
    exact hm hz
  exact closed _ (U.isOpen.isClosed_compl.preimage hi.continuous) ne

theorem stoll_section_unit (hxC : topologicalKrullDim C.left ≤ 1)
    (U : C.left.Opens) [Nonempty U] (d : Γ(C.left,U)) (hd : d ≠ 0) :
    {x : Pts | ¬ ∃ h : pointSupport C x ∈ U,
      IsUnit (C.left.presheaf.germ U _ h d)}.Finite := by
  have hn : C.left.germToFunctionField U d ≠ 0 := by
    intro e
    exact hd (C.left.germToFunctionField_injective U (e.trans (map_zero _).symm))
  apply ((stoll_open_cofinite C hxC U).union
    (stoll_regular_cofinite C hxC (C.left.germToFunctionField U d)⁻¹)).subset
  intro x hx
  by_contra h
  simp only [Set.mem_union,Set.mem_setOf_eq,not_or,not_not] at h
  obtain ⟨hu,y,hy⟩ := h
  apply hx
  have hm : (C.left.presheaf.germ U _ hu d : stollStalk C x) * y = 1 := by
    apply IsFractionRing.injective (stollStalk C x) F
    rw [map_mul,map_one,hy,C.left.algebraMap_germ_eq_germToFunctionField hu d]
    exact mul_inv_cancel₀ hn
  exact ⟨hu,⟨⟨_,y,hm,(mul_comm _ _).trans hm⟩,rfl⟩⟩

end
end Q484.Curve
