import Q484.Spectral.LatticeLocations
import Q484.Spectral.SweepMesh

namespace Q484.Spectral
noncomputable section

variable {r R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)

theorem latticeLocations_reached (y : ↥(latticeLocations P)) :
    y.val ∈ reachedChecks R Finset.univ := by
  rcases Finset.mem_union.mp y.property with h | h
  · obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
  · exact h

def latticePhysical (y : ↥(latticeLocations P)) : ℝ × ℝ :=
  (R : ℝ)⁻¹ • latticePoint x origin y.val

def latticeMeshMap (y : ↥(latticeLocations P)) :
    ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) :=
  ⟨sweepSnap δ (latticePhysical P x origin y),
    sweepMesh_reached hR x origin Finset.univ y.val (latticeLocations_reached P y) hδ⟩

theorem latticeMeshMap_length (y : ↥(latticeLocations P)) :
    cartesianLength (latticePhysical P x origin y) (latticeMeshMap P x origin hR hδ y).val ≤
      2 * δ :=
  sweepSnap_length hδ _

theorem latticeMeshMap_transport (bits : ↥(latticeLocations P) → ℝ)
    (hb : ∀ y, 0 ≤ bits y) :
    ∑ y, cartesianLength (latticePhysical P x origin y)
      (latticeMeshMap P x origin hR hδ y).val * bits y ≤ 2 * δ * ∑ y, bits y :=
  sweepMesh_transport hδ Finset.univ (latticePhysical P x origin) bits hb

end
end Q484.Spectral
