import Q484.Curve.KernelRank
import Q484.Curve.FreeLattice

namespace Q484.Curve
open Module

theorem trace_rank_difference {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (tr : X →+ Y) (inc : Y →+ X) (h : ∀ y, tr (inc y) = 5 • y)
    (hr : finrank ℤ tr.ker = 2) : finrank ℤ X = finrank ℤ Y + 2 := by
  obtain ⟨s,b,ib,fb⟩ := free_lattice Y
  obtain ⟨r,g,ig,fg⟩ := free_lattice X
  have he := traceKernelRankFormula tr inc h g ig fg b ib fb
  unfold Module.finrank
  rw [rank_of_index_lattice g ig fg,rank_of_index_lattice b ib fb]
  rw [hr] at he
  simpa using he

end Q484.Curve

