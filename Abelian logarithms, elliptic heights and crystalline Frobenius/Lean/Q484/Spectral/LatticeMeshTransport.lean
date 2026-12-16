import Q484.Spectral.LatticeMeshAllowance
import Q484.Spectral.LatticeMeshProjection
import Q484.Spectral.MeshPlacedCost
import Q484.Spectral.SystemIncidence

namespace Q484.Spectral
noncomputable section
open Real Finset
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)
  {a M A L δ l u : ℝ}

theorem latticeMeshTransport (p : GridProfile r R l u)
    (H : OrdinarySystem ↥(latticeLocations P))
    (V : latticeOutputs (chamberPorts P c) → latticeInputs (chamberPorts P c) → ℂ)
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R) (hδ : 0 < δ)
    (K : OrdinarySystem ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ)) (b : ℝ)
    (move : ∀ U : (∀ y, latticeBoundaryAlphabet P y) → ℂ, U ≠ 0 →
      b * (log (K.placed (latticeMeshMap P x origin hR hδ) (latticeBoundaryAlphabet P) U) /
        log 2) ≤ a * (log (H.value (latticeBoundaryAlphabet P) U) / log 2) +
          latticeMeshLoss P x origin hR hδ)
    (hn : V ≠ 0)
    (physical : gridMatrixCost (latticeLocatedEquiv c) H a V ≤ gridAllowance r R M A L l u 0 0 p) :
    gridMatrixCost (latticeMeshEquiv c (latticeMeshMap P x origin hR hδ)) K b V ≤
      gridAllowance r R M A L l u (2 * ∑ j, ((P j).sites.card : ℝ) * r * (P j).m) δ p := by
  have hmove := move _ ((gridReindex_ne_zero (latticeLocatedEquiv c) V).mpr hn)
  have he := meshPlacedCost (latticeMeshMap P x origin hR hδ)
    (latticeBoundaryAlphabet P) (latticeLocatedEquiv c) K b V
    (fun s => (inferInstance : Fintype (incidenceBasis (latticeMeshMap P x origin hR hδ)
      (latticeBoundaryAlphabet P) s)))
  exact latticeMeshAllowance P x origin hR hδ p physical (he.le.trans hmove)

end
end Q484.Spectral
