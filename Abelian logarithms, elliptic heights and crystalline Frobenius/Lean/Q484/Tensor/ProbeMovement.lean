import Q484.Spectral.LatticeMeshAllowance
import Q484.Spectral.SystemIncidence

namespace Q484.Tensor
open Q484.Spectral Real
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive

abbrev ProbeGlobalCost :=
  ∀ (Y : Type) [Fintype Y], (Y → ℝ × ℝ) →
    ∀ (D : Y → Type) [∀ y, Fintype (D y)], ((∀ y, D y) → ℂ) → ℝ

def ProbeMovementLaw (cost : ProbeGlobalCost) : Prop :=
  ∀ (Y : Type) [Fintype Y] (source target : Y → ℝ × ℝ)
    (D : Y → Type) [∀ y, Fintype (D y)] (U : (∀ y, D y) → ℂ), U ≠ 0 →
    cost Y target D U ≤ cost Y source D U +
      ∑ y, cartesianLength (source y) (target y) * (log (Fintype.card (D y)) / log 2)

variable {r R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)
  (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
  (H : OrdinarySystem ↥(latticeLocations P)) (a : ℝ)
  (K : OrdinarySystem ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ)) (b : ℝ)

theorem probeMovement (cost : ProbeGlobalCost) (move : ProbeMovementLaw cost)
    (source : ∀ (D : ↥(latticeLocations P) → Type) [∀ y, Fintype (D y)]
      (U : (∀ y, D y) → ℂ), U ≠ 0 →
      cost _ (latticePhysical P x origin) D U = a * (log (H.value D U) / log 2))
    (target : ∀ (D : ↥(latticeLocations P) → Type) [∀ y, Fintype (D y)]
      (U : (∀ y, D y) → ℂ), U ≠ 0 →
      cost _ (fun y => (latticeMeshMap P x origin hR hδ y).val) D U =
        b * (log (K.placed (latticeMeshMap P x origin hR hδ) D U) / log 2)) :
    ∀ U : (∀ y, latticeBoundaryAlphabet P y) → ℂ, U ≠ 0 →
      b * (log (K.placed (latticeMeshMap P x origin hR hδ) (latticeBoundaryAlphabet P) U) /
        log 2) ≤ a * (log (H.value (latticeBoundaryAlphabet P) U) / log 2) +
          latticeMeshLoss P x origin hR hδ := by
  intro U hU
  have hm := move _ (latticePhysical P x origin)
    (fun y => (latticeMeshMap P x origin hR hδ y).val) (latticeBoundaryAlphabet P) U hU
  rw [target _ U hU, source _ U hU] at hm
  exact hm

end
end Q484.Tensor
