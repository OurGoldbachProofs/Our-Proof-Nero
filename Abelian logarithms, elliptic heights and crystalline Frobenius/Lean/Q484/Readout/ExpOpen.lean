import Mathlib

open Topology
namespace Q484.Readout

theorem exp_surjective_of_range_mem_nhds {V C : Type*} [AddGroup V] [AddGroup C]
    [TopologicalSpace C] [IsTopologicalAddGroup C] [ConnectedSpace C]
    (exp : V →+ C) (h : (exp.range : Set C) ∈ 𝓝 (0 : C)) : Function.Surjective exp := by
  have ho : IsOpen (exp.range : Set C) := exp.range.isOpen_of_mem_nhds h
  have hc : IsClopen (exp.range : Set C) := ⟨exp.range.isClosed_of_isOpen ho, ho⟩
  have hu := hc.eq_univ ⟨0, exp.range.zero_mem⟩
  intro c
  change c ∈ (exp.range : Set C)
  rw [hu]
  exact Set.mem_univ _

end Q484.Readout
