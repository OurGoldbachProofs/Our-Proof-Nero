import Q484.Tensor.ProbeRescale

namespace Q484.Tensor
open Q484.Spectral Real
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)
  (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
  (H : OrdinarySystem ↥(latticeLocations P)) (a : ℝ)
  (K : OrdinarySystem ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ)) (b : ℝ)
  (Q : (Fin r → Fin R) → OrdinarySystem (Fin r)) (t : (Fin r → Fin R) → ℝ)

def ProbeTravel : Prop :=
  (∀ o (B : (∀ s, latticeBlockAlphabet P s) → ℂ), B ≠ 0 →
    a * (log (H.placed (latticeLocation P o) (latticeBlockAlphabet P) B) / log 2) ≤
      t o * (log ((Q o).value (latticeBlockAlphabet P) B) / log 2) / R) ∧
  (∀ U : (∀ y, latticeBoundaryAlphabet P y) → ℂ, U ≠ 0 →
    b * (log (K.placed (latticeMeshMap P x origin hR hδ) (latticeBoundaryAlphabet P) U) /
      log 2) ≤ a * (log (H.value (latticeBoundaryAlphabet P) U) / log 2) +
        latticeMeshLoss P x origin hR hδ)

theorem probeTravel (cost : ProbeGlobalCost) (move : ProbeMovementLaw cost)
    (source : ProbeNormal cost (latticePhysical P x origin) H a)
    (target : ProbeNormal cost (fun y : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) => y.val) K b)
    (tile : ∀ o, ProbeNormal (probeLocalCost cost R (probeShift x origin o)) x (Q o) (t o)) :
    ProbeTravel P x origin hR hδ H a K b Q t :=
  ⟨fun o => probeRescale P x origin hR cost H a source o (Q o) (t o) (tile o),
    probeMovement P x origin hR hδ H a K b cost move source.value
      (target.placed (latticeMeshMap P x origin hR hδ))⟩

end
end Q484.Tensor
