import Q484.Height.BernardiShrink

namespace Q484.Height
open Filter Topology

theorem bernardi_local_open {E K : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    [Add K] (l : E → K)
    (h : ∀ᶠ z : E × E in 𝓝 0, l (z.1 + z.2) = l z.1 + l z.2) :
    ∃ U : AddSubgroup E, IsOpen (U : Set E) ∧
      ∀ x ∈ U, ∀ y ∈ U, l (x+y) = l x + l y := by
  change {z : E × E | l (z.1 + z.2) = l z.1 + l z.2} ∈ 𝓝 ((0 : E), (0 : E)) at h
  rw [nhds_prod_eq] at h
  obtain ⟨V,hV,W,hW,hVW⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨U,hU,sub⟩ := bernardi_shrink (inter_mem hV hW)
  exact ⟨U,hU,fun x hx y hy => @hVW (x,y) ⟨(sub hx).1,(sub hy).2⟩⟩

end Q484.Height
