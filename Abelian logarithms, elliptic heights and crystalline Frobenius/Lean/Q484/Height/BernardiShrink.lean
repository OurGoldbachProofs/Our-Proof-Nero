import Mathlib

namespace Q484.Height
open Topology

theorem bernardi_shrink {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    {V : Set E} (hV : V ∈ 𝓝 (0 : E)) :
    ∃ U : AddSubgroup E, IsOpen (U : Set E) ∧ (U : Set E) ⊆ V := by
  obtain ⟨W,hWV,hW,h0⟩ := mem_nhds_iff.mp hV
  obtain ⟨S,hS,h0S,hSW⟩ := exists_isClopen_mem_of_isOpen hW h0
  obtain ⟨U,hU⟩ := IsTopologicalAddGroup.exist_openAddSubgroup_sub_clopen_nhds_of_zero hS h0S
  exact ⟨U.toAddSubgroup, U.isOpen, hU.trans (hSW.trans hWV)⟩

end Q484.Height
