import Mathlib
open Topology Set Filter
namespace Sym.Midpoint
theorem open_projection {J K : Type*} [AddCommGroup J] [TopologicalSpace J]
    [IsTopologicalAddGroup J] [CompactSpace J] [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [T2Space K] (π : J →+ K) (hc : Continuous π)
    (hs : Function.Surjective π) : IsOpenMap π := by
  intro U hU
  have h : IsOpen (π ⁻¹' (π '' U)) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨y,hy,eq⟩
    have op := hU.preimage (show Continuous (fun z : J => z - x + y) by fun_prop)
    have mem : x ∈ (fun z : J => z - x + y) ⁻¹' U := by simpa using hy
    refine mem_of_superset (op.mem_nhds mem) ?_
    exact fun z hz => ⟨z-x+y,hz,by rw [map_add,map_sub,eq,sub_add_cancel]⟩
  have cl := hc.isClosedMap _ h.isClosed_compl
  rw [← preimage_compl, image_preimage_eq _ hs] at cl
  exact isClosed_compl_iff.mp cl
#print axioms open_projection
end Sym.Midpoint
