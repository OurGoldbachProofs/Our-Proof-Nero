import Q484.MovingCompare.Spaces
import Q484.Main.StageLattice
import Q484.Stopping.Complexify

namespace Q484.NodeVary
open Q484.Stopping Q484.MovingCompare Q484.Main
variable {κ : Type} [Fintype κ]

theorem lattice_equationSpace (F : Set (κ → ℤ)) :
    lattice (equationSpace ℚ F) = integralSolutions F := by
  ext v
  change (fun i => (v i : ℚ)) ∈ equationSpace ℚ F ↔ v ∈ integralSolutions F
  rw [equationSpace_rat, integralSolutions_complex]
  simp

theorem mem_complexSpace_equationSpace (F : Set (κ → ℤ)) {v : κ → ℂ}
    (hv : v ∈ equationSpace ℂ F) :
    WithLp.toLp 2 v ∈ complexSpace (equationSpace ℚ F) := by
  rw [equationSpace_complexify] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

#print axioms lattice_equationSpace
#print axioms mem_complexSpace_equationSpace

end Q484.NodeVary
